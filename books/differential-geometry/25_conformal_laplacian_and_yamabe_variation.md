# 第二十五章　怎样把常标量曲率问题改写成一个函数方程

本章从共形标量曲率变换律出发，通过适当的幂函数代换消去梯度平方项，将常标量曲率条件化为半线性椭圆方程。进一步推导其归一化总标量曲率泛函、固定体积的变分方程及欧氏坐标中的球面解。此处仅讨论方程与变分原理，不涉及 Yamabe 极小值的存在性定理。

## 25.1　选哪个幂，才能让梯度平方消失

设 $n\ge3$，沿用[第二十四章](24_conformal_changes_of_connection_and_curvature.md)的 $\Delta_g=\operatorname{div}_g\nabla$ 约定。记 $S_g=\operatorname{Scal}_g$，并定义
$$
a_n=\frac{4(n-1)}{n-2},\qquad
p=\frac{2n}{n-2},\qquad
g_u=u^{4/(n-2)}g,\qquad
L_g=-a_n\Delta_g+S_g
$$
其中 $u$ 是光滑正函数，$L_g$ 中的 $S_g$ 按乘法算子理解。

**命题 25.1（共形 Laplace 算子）。** 对 $g_u$，有
$$
S_{g_u}=u^{-(p-1)}L_gu,\qquad
dV_{g_u}=u^p dV_g .
\tag{25.1}
$$
对任意光滑函数 $v$，还满足
$$
L_{g_u}v=u^{-(p-1)}L_g(uv).
\tag{25.2}
$$
**证明。** 写 $\omega=\tfrac{2}{n-2}\log u$。则
$$
\Delta_g\log u=\frac{\Delta_g u}{u}-\frac{|\nabla u|^2}{u^2},\qquad
|\nabla\omega|^2=\frac{4}{(n-2)^2}\frac{|\nabla u|^2}{u^2}.
$$
在式（24.3）的标量曲率公式中，$\Delta_g\omega$ 贡献的梯度平方项系数为 $+a_n$，$|\nabla\omega|^2$ 贡献的系数为 $-a_n$。相消后乘 $e^{-2\omega}=u^{-4/(n-2)}$，得到式（25.1）的第一式。度量矩阵行列式的缩放因子为 $u^{4n/(n-2)}$，取平方根得到第二式。若 $v>0$，在 $g$ 下作因子为 $u$ 的共形变换，再以 $g_u$ 为基准作因子为 $v$ 的共形变换，所得度量为 $g_{uv}$。分别将式（25.1）应用于复合因子 $uv$ 和以 $u$ 变换后的因子 $v$，比较标量曲率即得式（25.2）。两边都是关于 $v$ 的线性微分算子；任意 $v$ 在每一点的小邻域内均可写成两个正函数之差，故该式对一般 $v$ 也成立。

特别地，要使 $g_u$ 的标量曲率恒为常数 $\lambda$，只需且必须
$$
L_gu=\lambda u^{p-1},\qquad u>0.
\tag{25.3}
$$
上述方程只规定标量曲率，并不要求截面曲率恒定或 Ricci 张量与新度量成比例。二维情形不适用含 $n-2$ 的定义，应采用第二十四章的高斯曲率变换公式。

## 25.2　为什么变分要把体积除出去

现在设 $M$ 紧、无边界。由式（25.1）与分部积分，
$$
\int_M S_{g_u}\,dV_{g_u}
=\int_M uL_gu\,dV_g
=\int_M (a_n|\nabla u|_g^2+S_gu^2)\,dV_g.
$$
记最后一个积分为 $E_g(u)$，再令 $I_g(u)=\int_M u^p\,dV_g$，则按总体积归一的总标量曲率是
$$
\mathcal Y_g(u)=\frac{E_g(u)}{I_g(u)^{2/p}}\quad(u>0).
\tag{25.4}
$$
当 $u$ 乘以正的全局常数时，分子与分母均乘以该常数的平方，故该泛函在度量的整体常数缩放下不变。

**命题 25.2（临界点方程）。** 正光滑函数 $u$ 是式（25.4）的临界点，当且仅当满足式（25.3），此时 $\lambda=E_g(u)/I_g(u)$。

**证明。** 以任意光滑 $\varphi$ 作变分 $u+\varepsilon\varphi$，紧性与 $u>0$ 允许统一的小 $\varepsilon$。分子导数是 $2\int\varphi L_gu\,dV_g$，分母内的 $I_g$ 导数是 $p\int u^{p-1}\varphi\,dV_g$。商的导数因此为
$$
2 I_g(u)^{-2/p}
\int_M \varphi\left(L_gu-\frac{E_g(u)}{I_g(u)}u^{p-1}\right)dV_g .
$$
由变分基本引理，导数对所有光滑测试函数为零等价于括号内的函数恒为零，即式（25.3）。反之，代入该方程即得临界点条件。将方程乘以 $u$ 并积分也得到 $\lambda=E_g(u)/I_g(u)$。

式（25.2）表明归一化总标量曲率是共形度量本身的泛函，不依赖基准度量的选取：以 $g_u$ 为基准再取因子 $v$，与以 $g$ 为基准直接取因子 $uv$ 得到同一体积及总标量曲率，故 $\mathcal Y_{g_u}(v)=\mathcal Y_g(uv)$。关于该算子与 Yamabe 问题，参阅 [Lee 与 Parker 的原文 §2](https://users.math.msu.edu/users/parker/YamabeProblem.pdf#page=2)。上述推导建立变分原理与等价的微分方程，但临界指数下极小值的存在性尚需独立证明。

## 25.3　欧氏坐标中的圆球解

在 $\mathbb R^n$ 上取平度量，令 $r=|x|$、$k=(n-2)/2$，考虑
$$
u(x)=\left(\frac{2}{1+r^2}\right)^k.
$$
用径向 Laplace 公式 $\Delta u=u''(r)+(n-1)u'(r)/r$（在 $r=0$ 取连续极限）计算：
$$
\Delta u=-\,n(n-2)\frac{u}{(1+r^2)^2}.
$$
将两次求导所得各项通分为 $(1+r^2)^{k+2}$，其中含 $r^2$ 的分子项因 $2(k+1)=n$ 而相消。由 $u^{p-2}=4/(1+r^2)^2$，得到 $-a_n\Delta u=n(n-1)u^{p-1}$。此结果与单位圆球的标量曲率一致：逆球极投影
$$
x\longmapsto \left(\frac{2x}{1+r^2},\frac{r^2-1}{1+r^2}\right)
$$
把圆球度量拉回为 $(2/(1+r^2))^2g_{\mathrm{eucl}}=g_u$。例如对切向量 $V$，微分的前 $n$ 个分量是 $2V/(1+r^2)-4x\langle x,V\rangle/(1+r^2)^2$，最后一分量是 $4\langle x,V\rangle/(1+r^2)^2$；平方相加后含内积平方的两项相消，只余 $4|V|^2/(1+r^2)^2$。

该解由直接计算构造于非紧欧氏空间，并不依赖闭流形上的存在性理论。以下习题将说明，在欧氏伸缩下相应积分及归一化能量保持不变；这正是该指数具有临界性质的一种表现。

## 习题

[查看本章题解](SOLUTIONS.md#第二十五章)

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** $g$ 已有常标量曲率 $S$。取 $u=c>0$，求新标量曲率、总体积和式（25.4）的值，核对该值为何与 $c$ 无关。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** 取闭流形上的 $u>0$ 满足 $I_g(u)=1$。若 $u$ 仅被告知为约束 $I_g=1$ 下的临界点，而不是式（25.4）的临界点，证明它仍满足同一个常标量曲率方程。给出拉格朗日乘子与 $E_g(u)$ 的关系。

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 在闭的平坦 $n$ 维环面上，若正函数 $u$ 给出的共形度量有常标量曲率，证明该常数必须为零且 $u$ 必为常数。

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** 对欧氏圆球解 $u$，取 $u_\sigma(x)=\sigma^{(n-2)/2}u(\sigma x)$，$\sigma>0$。求两项 $\int u_\sigma^p$、$\int|\nabla u_\sigma|^2$ 随 $\sigma$ 的变化，核对 $u_\sigma$ 仍满足常标量曲率 $n(n-1)$ 的方程。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 在第 4 题中令 $\sigma\to\infty$。证明 $u_\sigma$ 在每个 $x\ne0$ 处趋于零，却没有强 $L^p(\mathbb R^n)$ 收敛的子列。指出固定哪一个积分不足以排除这个现象。

</div>
