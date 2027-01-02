# 第九十五章　Šmulian 引理与范数的逐点可微性

第九十章讨论了一致光滑性及范数一阶余项在单位球面上的一致估计。逐点可微性则是局部性质，而且各方向差商收敛并不蕴涵关于方向的一致收敛。本章利用对偶单位球中的近似支持泛函，给出 Gâteaux 可微性与 Fréchet 可微性的两个几何判据。最后以 $c_0$ 和 $\ell^1$ 的标准范数对照，说明两类可微性的区别。

## 95.1 支持泛函和两类导数

设 $X$ 为非零实或复 Banach 空间、$x\in S_X$，令

$$
J(x)=\{\varphi\in B_{X^*}:\operatorname{Re}\varphi(x)=1\}.
$$

由 Hahn–Banach 定理 $J(x)$ 非空，且其中泛函的范数为一、在 $x$ 的值为实数一。范数在 $x$ 处 Gâteaux 可微，指存在连续实线性泛函 $D$，使对每个固定方向 $h$，

$$
\lim_{t\to0,\ t\in\mathbb R}\frac{\|x+th\|-1}{t}=D(h).
$$

若进一步

$$
\|x+h\|=1+D(h)+o(\|h\|)\qquad(h\to0),
$$

即归一化余项关于扰动方向一致趋零，则称范数在该点 Fréchet 可微。复空间的范数以底层实空间上的导数理解；复线性支持泛函 $\varphi$ 对应实导数 $\operatorname{Re}\varphi$。

**Gâteaux 判据。** 范数在 $x$ 处 Gâteaux 可微，当且仅当 $J(x)$ 为单点集。

若导数存在，由任一 $\varphi\in J(x)$ 有 $\|x+th\|\ge1+t\operatorname{Re}\varphi(h)$。分别取 $t>0$ 和 $t<0$ 得 $D(h)=\operatorname{Re}\varphi(h)$，故所有支持泛函的实部相同；在复情形再代入 $ih$ 可得虚部亦相同，故唯一。

反过来假设 $J(x)=\{\varphi\}$。固定 $h$，对充分小的 $t>0$，选单位支持泛函 $\varphi_t$ 使 $\operatorname{Re}\varphi_t(x+th)=\|x+th\|$。于是

$$
\operatorname{Re}\varphi_t(x)\ge1-2t\|h\|,\qquad
\operatorname{Re}\varphi(h)\le\frac{\|x+th\|-1}{t}\le\operatorname{Re}\varphi_t(h).
$$

若右端不趋于 $\operatorname{Re}\varphi(h)$，可选 $t_j\downarrow0$ 使二者之差的绝对值存在统一正下界。将 $\varphi_{t_j}$ 限于有限维空间 $\operatorname{span}_{\mathbb K}\{x,h\}$；其限制泛函位于有限维对偶单位球，存在范数收敛子列，极限在 $x$ 取实部一且范数至多一。Hahn–Banach 将该极限泛函等范数延拓至 $X$，延拓属于 $J(x)$，所以该限制极限必须是 $\varphi$ 的限制，这与上述选择矛盾。故右端趋于相应导数值，得到正向差商极限；把 $h$ 换为 $-h$ 又得负向差商极限，因此导数为 $\operatorname{Re}\varphi$。

## 95.2 Šmulian 的 Fréchet 切片判据

对 $\delta>0$，定义近似支持切片

$$
U_\delta(x)=\{\psi\in B_{X^*}:\operatorname{Re}\psi(x)>1-\delta\}.
$$

Šmulian 引理断言：范数在 $x$ 处 Fréchet 可微，当且仅当

$$
\lim_{\delta\downarrow0}\operatorname{diam}_{X^*}U_\delta(x)=0.
$$

**必要性。** 若范数 Fréchet 可微，按 95.1 其导数为唯一 $\varphi\in J(x)$ 的实部。对任意 $\eta>0$，选择 $t>0$ 足够小，使对所有 $v\in S_X$，

$$
\|x+tv\|\le1+t\operatorname{Re}\varphi(v)+\eta t.
$$

若 $\psi\in U_\delta(x)$，则

$$
1-\delta+t\operatorname{Re}\psi(v)<\operatorname{Re}\psi(x+tv)\le\|x+tv\|.
$$

故 $\operatorname{Re}(\psi-\varphi)(v)\le\eta+\delta/t$。在实情形中可改变 $v$ 的符号，在复情形中可将其乘以适当的单位模标量以使泛函值为非负实数，在单位球面上取上确界得到 $\|\psi-\varphi\|\le\eta+\delta/t$。先取 $t$ 适合任意小的 $\eta$，再令 $\delta\downarrow0$，可得 $\operatorname{diam}U_\delta(x)\to0$。

**充分性。** 因 $J(x)\subset U_\delta(x)$，直径趋零首先推出 $J(x)=\{\varphi\}$。对 $h\ne0$ 足够小，选 $x+h$ 的单位支持泛函 $\psi_h$。有 $\operatorname{Re}\psi_h(x)\ge\|x+h\|-\|h\|\ge1-2\|h\|$，故 $\psi_h\in U_{3\|h\|}(x)$。由支持关系，

$$
0\le\|x+h\|-1-\operatorname{Re}\varphi(h)
\le\operatorname{Re}(\psi_h-\varphi)(h)
\le\|h\|\operatorname{diam}U_{3\|h\|}(x).
$$

除以 $\|h\|$ 后右端趋零，因此 Fréchet 可微。该判据是逐点的；切片直径在各点分别趋于零，并不直接给出单位球面上余项的一致估计。

## 95.3 序列式与两种例子

切片直径判据还等价于：任意两个对偶单位球序列 $(\varphi_n),(\psi_n)$，若 $\operatorname{Re}\varphi_n(x)\to1$ 且 $\operatorname{Re}\psi_n(x)\to1$，则 $\|\varphi_n-\psi_n\|\to0$。必要性由切片直径估计直接得出；证明充分性时，若直径不趋零，可在厚度趋于零的切片中选取距离具有统一正下界的两列点，即得矛盾。特别在 Fréchet 可微点，每个近似支持序列都范数收敛于唯一支持泛函。

对 $c_0$ 的标准上确界范数：非零 $x$ 的最大坐标模一定达到，因为坐标趋于零。若取得最大模的坐标唯一，记为 $k$，则 $|x_k|$ 与其余坐标模的上确界之间有严格正的间隔；对充分小的 $\|h\|_\infty$，取最大模的坐标仍为 $k$，故局部范数就是 $|x_k+h_k|$，Fréchet 导数由相应坐标的模函数给出。若多个坐标同达最大值，在 $x/\|x\|$ 处就存在至少两个不同的支持坐标泛函，故范数不 Gâteaux 可微。

对 $\ell^1$ 的标准范数，若单位 $x$ 的每个坐标均非零，则 $J(x)$ 中唯一泛函的坐标为 $\overline{x_j}/|x_j|$（按 $\varphi(h)=\sum_j\varphi_j h_j$ 的写法）；因为对偶单位球每个坐标模不超过一，要使 $\operatorname{Re}\varphi(x)=\sum_j|x_j|=1$，每个非零坐标的贡献必须达到相应上界。因此范数在该点 Gâteaux 可微。另一方面，取 $h^{(j)}=-2x_j e_j$，有 $\|h^{(j)}\|_1=2|x_j|\to0$，而 $\|x+h^{(j)}\|_1=1$、$\operatorname{Re}\varphi(h^{(j)})=-2|x_j|$，所以

$$
\frac{\|x+h^{(j)}\|_1-1-\operatorname{Re}\varphi(h^{(j)})}{\|h^{(j)}\|_1}=1.
$$

故该点不具有 Fréchet 可微性。若 $x$ 有零坐标，支持泛函在该坐标可不同，故范数在该点也不 Gâteaux 可微。这证明无限维 $\ell^1$ 的标准范数在任意非零点都不 Fréchet 可微，但在每个坐标非零的点是 Gâteaux 可微的。

## 95.4 习题

<div data-mb-exercise="ch95-ex01">

从唯一支持泛函出发，使用有限维限制与 Hahn–Banach 证明 Gâteaux 判据的充分性，并说明复空间情形中实导数与唯一复线性支持泛函实部的关系。

</div>

<div data-mb-exercise="ch95-ex02">

证明 Fréchet 可微推出近似支持切片直径趋零，说明先选步长 $t$、再选切片厚度 $\delta$ 的参数选择次序。

</div>

<div data-mb-exercise="ch95-ex03">

证明切片直径判据的序列等价形式，并利用支持 $x+h$ 的泛函推导 Fréchet 余项界。

</div>

<div data-mb-exercise="ch95-ex04">

在 $c_0$ 中给出范数 Fréchet 可微点和不 Gâteaux 可微点的显式例子，计算前者的导数。

</div>

<div data-mb-exercise="ch95-ex05">

取实 $\ell^1$ 的 $x=(2^{-j})_{j\ge1}$，证明在此点范数 Gâteaux 可微并写出导数，再用一个显式的扰动序列证明它不 Fréchet 可微。

</div>

[本章习题解答](SOLUTIONS.md#第九十五章)
