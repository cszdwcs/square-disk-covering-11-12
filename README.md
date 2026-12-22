# 单位正方形的 11 盘与 12 盘等圆覆盖

[中文 PDF · 7 页](square-cover-11-12.pdf) · [English PDF · 7 pages](square-cover-11-12-en.pdf) · [构型与接触点（下载后在浏览器打开）](figures.html)

**计算机辅助证明稿，供独立复核。** 本文研究最小公共半径、最优构型在正方形对称下的唯一性及定量刚性。稿件未经同行评议，尚未完成端到端形式化验证。

| 圆盘数 | 半径近似值 | 对边筛选后的记录 | 整数证书排除 | 剩余记录 |
|---:|---:|---:|---:|---:|
| 11 | 0.212516016493184 | 5,822 | 5,821 | 1 |
| 12 | 0.202275889208180 | 79,962 | 79,960 | 2，互为镜像 |

## Verification

Run **python verify.py** from the repository root with Python 3.12 and assertions enabled. Only the standard library is required. The programs replay the finite certificates. The geometric reduction and limiting argument still require independent mathematical review. This is a computer-assisted draft, not a peer-reviewed or fully formalized result.

## 复核方法

下载完整仓库并解压，在根目录使用 Python 3.12 运行下列命令。仅需标准库，无需联网。不要禁用断言。

~~~sh
python verify.py
~~~

单独复核某一例可运行 python n11/run.py 或 python n12/run.py。12 盘的整数证书分成四个 gzip 文件，程序按顺序直接读取。每个算例成功完成后输出一行 PASS。

程序重新枚举边界词及三角扇，比较关联记录集合，核对整数下界、剩余记录及有理根盒。连续几何归约、退化极限、折线覆盖和对称平均的数学论证见 PDF。复核时可先看第 3–4 页的枚举完备性，再对照第 5–8 页检查剩余图的取等条件。SHA256SUMS 给出正文与复核材料的文件校验值。

项目维护者 [@cszdwcs](https://github.com/cszdwcs)
