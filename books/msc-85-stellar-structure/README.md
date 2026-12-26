# 恒星结构的数学

已知星体的质量和半径，够不够推算它的中心压力？如果只差一条压力和密度的关系，怎样把它变成可解的方程？本书从球对称静力平衡出发，用多方状态方程构造可手算的星体，再比较星体同形膨缩时引力能和内能的变化。

读者需要一元微积分、基本常微分方程和牛顿力学。全书采用 SI 单位。三章都在牛顿、球对称模型中推导，静力部分忽略转动、磁场和相对论修正。第二章用幂律状态方程闭合力学模型，第三章另给出绝热体积变化的假设。

## 正文

1. [星体内部每一层如何承受上方的重量](01_spherical_mass_and_hydrostatic_equilibrium.md)。从球内质量与压强梯度算均匀球，证明中心正则，并比较同质量、同半径的两个剖面。
2. [给压力一条幂律，星体的形状如何出现](02_polytropes_and_lane_emden.md)。用比焓导出 Lane–Emden 方程，建立中心正解，计算解析例与质量、半径的缩放。
3. [压缩整颗星时，能量往哪边变](03_virial_identity_and_homologous_variations.md)。推导含表面项的静态标量维里恒等式，并找出固定质量的同形缩放族的临界绝热指数。

[习题解答](SOLUTIONS.md)

常微分方程的进一步阅读可从有限星面的数值定位出发，比较中心展开与表面边值。若要把温度与光度也定下来，还要引入产热、能量输运和匹配星面大气的边界条件。若要研究径向振动，则可把第 3 章统一的尺度因子换成依质量壳而变的位移，结合线性化的动量方程求频率。

## 课程资料

- 牛顿流体引力、质量坐标和热力学输入见式 (1.1)、(1.4)–(1.11)。[普林斯顿 AST 403《Equations of Stellar Structure》](https://www.astro.princeton.edu/~gk/A403/stellar.pdf)
- Lane–Emden 方程、解析剖面和质量半径缩放见式 (poly.3)–(poly.13)。[普林斯顿 AST 403《Polytropes》](https://www.astro.princeton.edu/~gk/A403/polytrop.pdf)
- 零外压时的压强积分关系，以及绝热变分的径向动力学，分别见式 (eql.1)–(eql.4) 和 (d.1)–(d.5)。[普林斯顿 AST 403《Stars in Hydrostatic Equilibrium》](https://www.astro.princeton.edu/~gk/A403/stareql.pdf) · [《Dynamical Stability of Spherical Stars》](https://www.astro.princeton.edu/~gk/A403/dynstab.pdf)

书稿采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 许可。
