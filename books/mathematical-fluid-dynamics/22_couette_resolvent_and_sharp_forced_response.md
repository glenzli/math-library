# 第二十二章　不断推一个有剪切的流，稳态响应能有多大

[上一章](21_couette_enhanced_dissipation_and_exact_semigroup.md)给了统一的受迫涡量上界，但没有回答它是否可达。考虑单一时间频率的外力：剪切不断移动纵向频率，而外力在同一个频率图样上反复作用。问题变成求一个带一阶漂移和二次吸收的逆算子。它不只有上界；选对外力宽度，就能给出同阶下界。

## 22.1　把时间积分变成稳态解算子

在无壁圆柱 $\mathbb T_{2\pi}\times\mathbb R$、无量纲的线性黏性 Couette 模型中，固定 $\nu>0$ 及非零横向 Fourier 模态 $k\in\mathbb Z\setminus\{0\}$。在纵向频率空间 $L^2(\mathbb R_\eta;\mathbb C)$ 上，记上一章的强连续半群为 $S_k(t)$，并用强导数定义生成元 $A_k$：
$$
 D(A_k)=\left\{u:\lim_{t\downarrow0}\frac{S_k(t)u-u}{t}
                        \text{ 在 }L^2\text{ 中存在}\right\},\qquad
 A_k u=\lim_{t\downarrow0}\frac{S_k(t)u-u}{t}.
$$
对紧支光滑 $u$，用 (21.2) 微分给出 $A_k u=k u'-\nu(k^2+\eta^2)u$，故定义域稠密。半群范数为 $\exp[-\nu k^2(t+t^3/12)]$，因为 (21.4) 的配方和窄频带下界对固定 $k$ 也成立。

**命题 22.1（非零模态的逆在每个谱参数处存在）。** 对任意 $\lambda\in\mathbb C$，下式在 $L^2$ 上定义有界算子，并且是 $\lambda I-A_k$ 的双侧逆：
$$
                   R_k(\lambda)f=\int_0^\infty e^{-\lambda t}S_k(t)f\,dt .
 \tag{22.1}
$$

**证明。** 积分是 $L^2$ 范数下收敛的积分，因为其被积范数至多
$e^{-(\operatorname{Re}\lambda)t-\nu k^2(t+t^3/12)}\|f\|_2$，三次负项压过任意线性项。由半群律，对 $u=R_k(\lambda)f$ 和 $d>0$，
$$
     S_k(d)u=e^{\lambda d}\left(u-\int_0^d e^{-\lambda t}S_k(t)f\,dt\right).
$$
强连续性使右边短积分除以 $d$ 趋于 $f$，因而 $u\in D(A_k)$ 且 $(\lambda I-A_k)u=f$。若 $w\in D(A_k)$，半群律使 $t\mapsto S_k(t)w$ 在 $t>0$ 可微，导数为 $S_k(t)A_kw$：例如右差商为 $S_k(t)$ 乘以 $w$ 在零的差商，左差商也由 $S_k(t-d)$ 的强连续性取相同极限。对 $e^{-\lambda t}S_k(t)w$ 求导并沿正时间积分，终点项随 $t\to\infty$ 消失，得 $R_k(\lambda)(\lambda I-A_k)w=w$。$\square$

生成元在这个定义域上是闭的：若 $w_j\to w$ 且 $A_k w_j\to v$，则 $w_j=R_k(0)(-A_kw_j)\to R_k(0)(-v)$，故 $w=R_k(0)(-v)$ 属于定义域且 $A_kw=v$。于是按闭算子的谱定义，在这一单模态空间上其谱为空。这并不要求半群为零；实际半群非零，只是其范数沿正时间比任意指数都降得更快。若把 $k=0$ 模态加回来，在 $\eta=0$ 附近选频带，$-\nu\eta^2$ 的乘法算子便没有有界的零参数逆。

对外力 $e^{i\beta t}f$，其中 $\beta\in\mathbb R$、$f\in L^2$，一个定义域内的特解是 $e^{i\beta t}R_k(i\beta)f$。任意初值的轻解与此特解的初始差按 $S_k(t)$ 演化；这由 Duhamel 公式或直接对特解求导得到。取两共轭模态可把结论转为实外力和实涡量。

## 22.2　振荡频率可以移走，黏性尺度不能

设 $M_\beta u(\eta)=e^{i(\beta/k)\eta}u(\eta)$。由 (21.2) 的频率平移，$S_k(t)M_\beta=e^{i\beta t}M_\beta S_k(t)$。代入 (22.1) 得
$$
                  R_k(i\beta)=M_\beta R_k(0)M_\beta^{-1}.
 \tag{22.2}
$$
所以在允许选择任意 $f$ 时，最坏响应并不依赖时间振荡频率。这个结论不说同一个 $f$ 在所有频率上响应相同；使界变紧的 $f$ 一般会随 $\beta$ 调整。

令 $L=(|k|/\nu)^{1/3}$、$\mu=(\nu k^2)^{1/3}$、$a=\nu k^2/\mu=\mu^2$。在 $\eta=\operatorname{sgn}(k)L\xi$ 下使用带因子 $L^{1/2}$ 的酉变量替换，紧支光滑函数上的 $-A_k$ 变成 $\mu B_a$，其中
$$
                            B_a=-\partial_\xi+\xi^2+a .
$$
这里 $B_a$ 的定义域取生成元在这次酉替换后的定义域，不额外选择边界条件。平移速度换成 $|k|/L=\mu$，吸收 $\nu\eta^2$ 换成 $\nu L^2\xi^2=\mu\xi^2$，所以这三个量是同一尺度上的贡献。

**定理 22.2（可达的响应量级）。** 存在绝对常数 $c,C>0$，使任意非零 $k$、$\nu>0$ 和 $\beta\in\mathbb R$ 满足
$$
  \frac{c}{(\nu k^2)^{1/3}+\nu k^2}
       \ \le\ \|R_k(i\beta)\|_{2\to2}\
       \le\ \frac{C}{(\nu k^2)^{1/3}+\nu k^2}.
 \tag{22.3}
$$

**证明。** 由 (22.1) 和半群范数，取 $\tau=\mu t$ 得
$$
 \|R_k(i\beta)\|\le \mu^{-1}\int_0^\infty
                     \exp(-a\tau-\tau^3/12)\,d\tau .
$$
当 $a\le1$ 时丢掉 $a\tau$ 项，积分不超过常数；当 $a\ge1$ 时丢掉三次项，积分不超过 $1/a$。合并得到 $C/[\mu(1+a)]$。为给下界，固定 $\phi\in C_c^\infty(\mathbb R)$ 且 $\|\phi\|_2=1$，记 $C_\phi=\|-\phi'+\xi^2\phi\|_2$。在尺度变量以 $\phi$ 作响应，所需外力为 $\mu B_a\phi$，范数至多 $\mu(C_\phi+a)$。因 $\mu B_a$ 可逆，这确是一个非零外力；取响应与外力范数之比给出 $1/[\mu(C_\phi+a)]$，再用 (22.2) 推广到任意 $\beta$。$\square$

**算例：固定第一横向模态。** 取 $k=1$，固定一份非零、归一化的光滑函数 $\phi$，且 $\phi$ 的频谱变量支撑在 $[-1,1]$；这里 $\phi$ 本身就以缩放后的纵向频率为变量。令
$$
        u_\nu(\eta)=\nu^{1/6}\phi(\nu^{1/3}\eta),\qquad
        f_\nu=-u_\nu'+\nu(1+\eta^2)u_\nu .
$$
则 $\|u_\nu\|_2=1$，$R_1(0)f_\nu=u_\nu$，且
$\|f_\nu\|_2\le\nu^{1/3}C_\phi+\nu$。无黏极限下，纵向频带宽度约为 $\nu^{-1/3}$：若把响应压到远窄于这个尺度，漂移微分的代价会变大；远宽于这个尺度，二次吸收的代价会变大。这里通过一份显式响应和对应外力证实 $\nu^{-1/3}$，不是从半群积分上界猜出它可以达到。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**22.1　整个复平面的解析依赖。** 从 (22.1) 证明 $\lambda\mapsto R_k(\lambda)$ 在整个复平面上按算子范数解析，并写出一阶导数的积分公式。

</div>

<div data-mb-exercise="ch22-ex02">

**22.2　同一频谱还是同一范数。** 若 $f_0=-A_ku_0$ 且 $u_0\in D(A_k)$，写出一个在时间频率 $\beta$ 上获得振幅 $M_\beta u_0$ 的外力。解释 (22.2) 为何不是 $R_k(i\beta)f_0=R_k(0)f_0$。

</div>

<div data-mb-exercise="ch22-ex03">

**22.3　强黏性或很大的横向波数。** 证明当 $a=(\nu k^2)^{2/3}\to\infty$ 时，$\nu k^2\|R_k(i\beta)\|\to 1$，并说明该结论是否需要固定 $\beta$。

</div>

<div data-mb-exercise="ch22-ex04">

**22.4　很小的黏性常数下，缩放逆算子是否收敛。** 在 $\xi$ 空间定义
$$
         (\mathcal S(\tau)f)(\xi)
            =\exp\!\left(-\int_0^\tau(\xi+r)^2\,dr\right)f(\xi+\tau).
$$
证明 $\|B_a^{-1}-\int_0^\infty\mathcal S(\tau)\,d\tau\|_{2\to2}=O(a)$ 当 $a\downarrow0$，并说明极限不是零算子。

</div>

<div data-mb-exercise="ch22-ex05">

**22.5　振荡外力开机，少了哪项初始响应。** 从零初值施加 $e^{i\beta t}f$，求 $\omega(t)$ 与周期特解之差，并给出范数的指数上界。

</div>
