# 第十章　圆球面的球谐谱与谱计数

在平直环面上，振型可以沿若干直线方向分别编号。到了球面，北极并不比赤道特殊，任何方向都可以转成极轴。此时更自然的编号不是各方向分开数几次起伏，而是看球面函数能否从某个次数的齐次调和多项式取出。一次多项式给出沿任意轴的正负两个半球，二次多项式则可以给出相交的几条零线。

要把这些例子变成整张谱表，需要两步：先从极坐标计算每个齐次次数对应的特征值，再证明普通多项式在球面上的限制都能拆成这样的振型。最后用这张谱表直接计数，并在二维球面上从热迹求出一个平直环面没有的常数项。

## 10.1 径向坐标下的欧氏 Laplace 算子

设 $d\ge2$、$R>0$，记 $S_R^d=\{x\in\mathbb R^{d+1}:|x|=R\}$，用欧氏诱导的圆度量与相应体积测度 $d\sigma_R$。记 $A_R$ 为球面上采用式（9.1）约定的非负 Laplace 算子，而 $\Delta_{\rm E}=\sum_{j=1}^{d+1}\partial_{x_j}^2$ 是欧氏空间内通常取正二阶导数之和的算子。两者符号不同，此处分别记名。

对 $x\ne0$，记 $r=|x|$、$\omega=x/r\in S_1^d$。欧氏度量在这些坐标中为 $dr^2+r^2g_1$：换 $r$ 沿单位法线移动，换 $\omega$ 沿球面切向移动，方向垂直，后者的长度乘以 $r$。体积密度因而具有因子 $r^d$，角向逆度量具有因子 $r^{-2}$。代入式（9.1）并留心符号，得到
$$
\Delta_{\rm E}=\partial_r^2+\frac{d}{r}\partial_r-\frac{1}{r^2}A_1 \qquad (r>0). \tag{10.1}
$$
此外 $x=R\omega$ 把球面度量拉回为 $R^2g_1$，由同一坐标公式知，$A_R$ 拉回后为 $R^{-2}A_1$。

令 $\mathcal P_\ell$ 是 $\mathbb R^{d+1}$ 上复系数 $\ell$ 次齐次多项式空间，$\mathcal H_\ell=\ker(\Delta_{\rm E}|_{\mathcal P_\ell})$ 是其中的调和多项式空间。对负的 $\ell$ 约定 $\mathcal P_\ell=\{0\}$。若 $H_\ell\in\mathcal H_\ell$，设 $Y(\omega)=H_\ell(\omega)$。由 $H_\ell(r\omega)=r^\ell Y(\omega)$ 和式（10.1），
$$
0=\Delta_{\rm E}H_\ell
=r^{\ell-2}\left(\ell(\ell+d-1)Y-A_1Y\right).
$$
所以限制 $H_\ell|_{S_R^d}$ 的特征值为
$$
\lambda_\ell=\frac{\ell(\ell+d-1)}{R^2}. \tag{10.2}
$$
齐次性还说明：若此限制为零，则 $H_\ell$ 在每条从原点出发的射线上都为零，故整个多项式为零。换句话说，限制不会把同阶调和多项式的维数压小。

**例题 10.1（无需选择极轴）。** 在 $\mathbb R^3$ 里，$x_1x_2x_3$ 的每个纯二阶导数都为零。它限制到 $S_R^2$ 后有特征值 $12/R^2$，零集是三张坐标平面切出的三条大圆。转动坐标可以改变这些大圆的方位，但仍给出同一特征值的振型。这些旋转后的振型并非按转动角度一一独立；要算出重数，需计算线性空间的维数。

## 10.2 齐次多项式的调和分解

不是每个齐次多项式都是调和的。例如 $|x|^2$ 在球面上只留下常数，不能算作二阶振型。发觉这一点后可反过来问：能否从一个齐次多项式中唯一剥掉整块 $|x|^2$ 乘上的低阶部分？

**引理 10.2（齐次调和分解）。** 对 $\ell\ge0$，
$$
\mathcal P_\ell
=\bigoplus_{j=0}^{\lfloor\ell/2\rfloor}|x|^{2j}\mathcal H_{\ell-2j}. \tag{10.3}
$$
特别地，$\mathcal P_\ell=\mathcal H_\ell\oplus |x|^2\mathcal P_{\ell-2}$。

**证明。** 若 $H_k\in\mathcal H_k$ 且 $j\ge1$，由式（10.1）和 $H_k(r\omega)=r^k H_k(\omega)$ 得
$$
\Delta_{\rm E}(|x|^{2j}H_k)
=2j(2k+2j+d-1)|x|^{2j-2}H_k. \tag{10.4}
$$
该式在 $x\ne0$ 上得到，由多项式恒等延到原点。次数 $\ell=0,1$ 时所有齐次多项式都调和，结论成立。设 $\ell\ge2$，且次数 $\ell-2$ 的分解已经建立。将后者乘以 $|x|^2$，得到 $|x|^2\mathcal P_{\ell-2}$ 的直接分解。式（10.4）把其中每个分量同构地送到 $\mathcal P_{\ell-2}$ 的对应分量，因为前面的系数严格为正。因此 $\Delta_{\rm E}:|x|^2\mathcal P_{\ell-2}\to\mathcal P_{\ell-2}$ 是线性同构。

对 $P\in\mathcal P_\ell$，存在唯一 $Q\in |x|^2\mathcal P_{\ell-2}$ 满足 $\Delta_{\rm E}Q=\Delta_{\rm E}P$，故 $P-Q$ 调和。于是直和 $\mathcal H_\ell\oplus|x|^2\mathcal P_{\ell-2}$ 成立，再用归纳假设展开后一块，得到式（10.3）。

**定理 10.3（球面的完整谱与重数）。** $S_R^d$ 的谱恰为式（10.2）在 $\ell=0,1,2,\ldots$ 处给出的各值。第 $\ell$ 阶的特征空间由 $\mathcal H_\ell$ 的限制给出，重数为
$$
m_\ell=\binom{\ell+d}{d}-\binom{\ell+d-2}{d}, \tag{10.5}
$$
其中当整数上标小于 $d$ 时，约定相应的二项式系数为零。

**证明。** 按 $(d+1)$ 个坐标的非负指数之和等于 $\ell$ 来数单项式，得 $\dim\mathcal P_\ell=\binom{\ell+d}{d}$。由引理 10.2 的两块直和与限制的单射性，得到式（10.5）。式（10.2）随 $\ell$ 严格增加。由无边界分部积分，两个不同次数的限制空间彼此正交。

任一多项式是有限个齐次部分的和。由式（10.3），它在 $S_R^d$ 上的限制是上述振型的有限和：在球面上乘以 $|x|^{2j}$ 只是乘常数 $R^{2j}$。实多项式限制包含常数、分离球面上的点并对乘法封闭，由 Stone–Weierstrass 定理在连续实函数中一致稠密。对实部虚部分别应用，便得复多项式限制在 $L^2(S_R^d)$ 中稠密。因而在每个有限维限制空间中选正交归一基后，把这些基合起来就是 $L^2$ 的完备基。现在可用引理 9.1，不会有其他谱值或漏掉的特征向量。

特别地在 $S_R^2$ 上，$m_\ell=2\ell+1$；在 $S_R^3$ 上，$m_\ell=(\ell+1)^2$。计算低阶振型及其维数的另一种方法可参阅 [Canzani 的 Laplace 算子讲义 §5.4](https://www.math.stonybrook.edu/~bishop/classes/math638.F20/Canzani_Laplacian_Notes.pdf#page=54)；上述证明利用式（10.4）给出了从原多项式剥出调和部分的直接做法。

## 10.3 球谐谱的精确计数与 Weyl 主项

**命题 10.4（球面的精确计数与 Weyl 主项）。** 对 $\Lambda\ge0$，设
$$
K_R(\Lambda)=\left\lfloor
\frac{\sqrt{(d-1)^2+4R^2\Lambda}-(d-1)}{2}
\right\rfloor.
$$
它是满足 $\lambda_\ell\le\Lambda$ 的最大次数。按重数计，
$$
N_{S_R^d}(\Lambda)
=\binom{K_R(\Lambda)+d}{d}+\binom{K_R(\Lambda)+d-1}{d}. \tag{10.6}
$$
因此当 $\Lambda\to\infty$，有
$$
N_{S_R^d}(\Lambda)\sim
\frac{\omega_d\,\operatorname{Vol}(S_R^d)}{(2\pi)^d}\Lambda^{d/2}.
$$

**证明。** $\lambda_\ell\le\Lambda$ 是关于非负整数 $\ell$ 的二次不等式，给出上式的根和取整。令 $p_\ell=\dim\mathcal P_\ell$。式（10.5）写成 $m_\ell=p_\ell-p_{\ell-2}$，加到 $K=K_R(\Lambda)$ 时，中间项全部抵消，只剩 $p_K+p_{K-1}$，得到式（10.6）。当 $\Lambda\to\infty$ 时，$K=R\sqrt\Lambda+O_d(1)$，而两个二项式系数都以 $K^d/d!$ 为首项，因此计数主项系数是 $2R^d/d!$。

为与第九章的常数对齐，记 $\sigma_d=\operatorname{Vol}(S_1^d)$。用极坐标计算各维的高斯积分，得
$\omega_d=\pi^{d/2}/\Gamma(1+d/2)$ 与 $\sigma_d=2\pi^{(d+1)/2}/\Gamma((d+1)/2)$。其中 $\Gamma(1+d/2)\Gamma((d+1)/2)=\sqrt{\pi}\,d!/2^d$：从 $d=0$ 的 $\Gamma(1)\Gamma(1/2)=\sqrt\pi$ 开始，用 $\Gamma(a+1)=a\Gamma(a)$ 可见 $d$ 每加一，乘积乘以 $(d+1)/2$。从而 $\omega_d\sigma_d/(2\pi)^d=2/d!$。再乘 $R^d$，就是所述系数。

将命题 10.4 代入命题 8.4 的计数到热迹公式，就得到 $Z_{S_R^d}(t)\sim\operatorname{Vol}(S_R^d)/(4\pi t)^{d/2}$。这说明平直环面与球面的首项可以一样；要找曲率留下的痕迹，需要进一步保留谱和的离散误差。

## 10.4 二维球面上的热迹常数

**命题 10.5（圆二球面的第一道修正）。** 令 $\tau=t/R^2$。对圆二球面，
$$
Z_{S_R^2}(t)=\frac1{\tau}+\frac13+O(\tau)\qquad(\tau\downarrow0). \tag{10.7}
$$
和式（9.5）对照，平直环面的对应误差指数衰减，而球面在体积首项之后仍留一个非零常数。

**证明。** 由定理 10.3，谱和等于 $\sum_{\ell\ge0}(2\ell+1)e^{-\tau\ell(\ell+1)}$。令 $h=\sqrt\tau$，$F(s)=2s e^{-s^2}$。把 $\ell(\ell+1)$ 配方后，
$$
Z_{S_R^2}(t)=e^{h^2/4}h^{-2}\left[h\sum_{\ell=0}^\infty F\big((\ell+\tfrac12)h\big)\right]. \tag{10.8}
$$
中括号是半轴上的中点求积。令 $I_j=[jh,(j+1)h]$、$s_j=(j+\tfrac12)h$。在 $s_j$ 处展开 $F$ 到三次，奇数次积分消失，可得
$$
\int_{I_j}F(s)\,ds
=hF(s_j)+\frac{h^3}{24}F''(s_j)
+O\left(h^5\sup_{I_j}|F^{(4)}|\right).
$$
余项可在全半轴相加。事实上 $h\sum_j\sup_{I_j}|F^{(4)}|
\le\int_0^\infty|F^{(4)}|+h\int_0^\infty|F^{(5)}|$：每一格内把函数的最大绝对值与任一点的绝对值比较，差不超过该格上导数绝对值的积分，再对任一点积分。高斯衰减保证右边在 $0<h\le1$ 一致有界。对 $F''$ 使用一次中点估计（展开到一次，二次余项用同一 $F^{(4)}$ 上界），得 $h\sum_j F''(s_j)=\int_0^\infty F''(s)\,ds+O(h^2)=-F'(0)+O(h^2)$。因此
$$
h\sum_jF(s_j)=\int_0^\infty F(s)\,ds+\frac{h^2}{24}F'(0)+O(h^4)
=1+\frac{h^2}{12}+O(h^4).
$$
代回式（10.8），$e^{h^2/4}=1+h^2/4+O(h^4)$，常数项是 $1/12+1/4=1/3$，给出式（10.7）。

这项常数来自圆球面的精确谱，而不是把一般曲率公式当作前提。半径缩放把体积首项从 $1/t$ 改为 $R^2/t$；常数项不随 $R$ 改变。一般闭流形上的热核局部系数，还不能由这一个算例推出。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1**　把 $x_1^2$ 在 $S_R^d$ 上写成常数和二阶球谐函数之和，求二阶部分的特征值与零集。说明零集为何不是一条大球面。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2**　在 $S_R^2$ 上，将谱值按非降次序、含重数列为 $\mu_1,\mu_2,\ldots$，其中 $\mu_1=0$。用取整函数给出 $\mu_j$ 的显式公式，并分别计算第 $25$ 项与第 $26$ 项。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3**　给定 $a,b,c\in\mathbb R$。在 $S_R^d$ 上求解
$$
A_R u=a x_1+b\left(x_1^2-\frac{R^2}{d+1}\right)+c.
$$
求可解条件，并在可解时写出唯一零均值光滑解。不只验证候选函数，也要证明没有其他零均值解。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4**　令 $\{Y_{\ell,\nu}:1\le\nu\le m_\ell\}$ 是第 $\ell$ 阶球谐空间在 $d\sigma_R$ 下的一组正交归一基。证明
$$
\sum_{\nu=1}^{m_\ell}|Y_{\ell,\nu}(x)|^2
=\frac{m_\ell}{\operatorname{Vol}(S_R^d)}
$$
对所有 $x$ 成立。再证明相应的投影核 $P_\ell(x,y)=\sum_\nu Y_{\ell,\nu}(x)\overline{Y_{\ell,\nu}(y)}$ 的绝对值不超过右边的常数。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5**　令正方形平直环面 $T_{(L,L)}$ 与 $S_R^2$ 面积相同。比较它们的第一正特征值及重数，并求 $\lim_{t\downarrow0}\big[Z_{S_R^2}(t)-Z_{T_{(L,L)}}(t)\big]$。

</div>
