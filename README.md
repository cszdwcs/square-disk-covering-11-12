# 单位正方形的 11 盘与 12 盘等圆覆盖

[中文 PDF · 7 页](square-cover-11-12.pdf) · [English PDF · 7 pages](square-cover-11-12-en.pdf) · [构型与接触点（下载后在浏览器打开）](figures.html)

**11 盘最小公共半径已有完整 Lean 证明。** [总定理](lean11/Final11.lean)给出一个实现精确半径的构型，并证明任意 11 盘覆盖的半径都不小于该值。[复验说明](lean11/README.md)列出定理及验证命令。12 盘结果、构型唯一性和定量刚性仍属于计算机辅助证明稿。稿件未经同行评议。

**A complete Lean proof of the minimum common radius for 11 disks** is available in [Final11.lean](lean11/Final11.lean). The theorem proves attainment and a matching universal lower bound. See the [proof guide](lean11/README.md) for replay instructions. The 12-disk result, configurational uniqueness and quantitative rigidity remain computer-assisted research claims. The manuscripts have not been peer reviewed.

| 圆盘数 | 半径近似值 | 对边筛选后的记录 | 整数证书排除 | 剩余记录 |
|---:|---:|---:|---:|---:|
| 11 | 0.212516016493184 | 5,822 | 5,821 | 1 |
| 12 | 0.202275889208180 | 79,962 | 79,960 | 2，互为镜像 |

## Verification

Run **python verify.py** from the repository root with Python 3.12 and assertions enabled. Only the standard library is required. The programs replay the finite certificates. The Python replay and the Lean proof are independent checks. For the 11-disk formal proof, follow the instructions in lean11/README.md.

## 复核方法

下载完整仓库并解压，在根目录使用 Python 3.12 运行下列命令。仅需标准库，无需联网。不要禁用断言。

~~~sh
python verify.py
~~~

单独复核某一例可运行 python n11/run.py 或 python n12/run.py。12 盘的整数证书分成四个 gzip 文件，程序按顺序直接读取。每个算例成功完成后输出一行 PASS。

程序重新枚举边界词及三角扇，比较关联记录集合，核对整数下界、剩余记录及有理根盒。连续几何归约、退化极限、折线覆盖和对称平均的数学论证见 PDF。复核时可先看第 3–4 页的枚举完备性，再对照第 5–7 页检查剩余图的取等条件。SHA256SUMS 给出正文与复核材料的文件校验值。

项目维护者 [@cszdwcs](https://github.com/cszdwcs)
