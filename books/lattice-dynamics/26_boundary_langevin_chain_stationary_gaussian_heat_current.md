# 第二十六章　只有两端接着热浴，为什么整条谐振链能形成稳态热流

前两章只接一个温度，讨论振动链的平衡涨落。现在让左端不断与一个温度交换能量，右端与另一个温度交换。内部弹簧不耗能，也没有自己的温度计负责按住它们的运动；为什么只靠两端的摩擦就足以消除初始振动，又怎样知道热量不是在某一节弹簧上越积越多？这个问题有两个独立的答案：用刚度矩阵证明所有模态都看得见热浴，再用逐点能量收支算出稳态热流。

## 1　惯性、弹簧、阻尼和噪声用同一组单位

取 $n\ge2$ 个单位质量的质点，位移、动量记为 $q,p\in\mathbb R^n$。令相邻弹簧刚度 $\kappa_j>0$（$1\le j<n$），固定在地面的刚度 $\nu_j>0$，势能为
$$
 \tfrac12 q^\top Kq
 =\tfrac12\sum_{j=1}^n\nu_j q_j^2+
    \tfrac12\sum_{j=1}^{n-1}\kappa_j(q_{j+1}-q_j)^2 .
$$
所以 $K$ 对称正定，是相邻非对角元为 $-\kappa_j$ 的三对角矩阵。至少这样的固定刚度保证没有自由漂移的整体平移方向；本章不把无固定势链的绝对位移当作可平稳的量。

两端热浴温度为 $T_L,T_R>0$、摩擦率为 $\gamma_L,\gamma_R>0$，选 Boltzmann 常数为一。记
$$
 \Gamma=\gamma_L e_1e_1^\top+\gamma_R e_ne_n^\top,\qquad
 W=\bigl[\sqrt{\gamma_L}e_1,\sqrt{\gamma_R}e_n\bigr],
 \qquad D_T=\operatorname{diag}(T_L,T_R).
$$
运动由线性 Langevin 方程给出：
$$
 dq=p\,dt,\qquad dp=-(Kq+\Gamma p)\,dt+\sqrt2\,W D_T^{1/2}\,dB_t, \tag{26.1}
$$
其中 $B_t$ 有两个独立标准 Brownian 分量。系数 $\sqrt{2\gamma_s T_s}$ 的意义是单个热浴同时给定一份摩擦和一份补回的动量方差，不能保留前者却用不相容的噪声尺度。

## 2　两端摩擦为什么能管到内部模态

**命题 26.1（唯一平稳 Gaussian 与协方差方程）。** 对上述链，状态 $X=(q,p)$ 的漂移矩阵和噪声协方差率为
$$
 A=\begin{pmatrix}0&I\\-K&-\Gamma\end{pmatrix},\qquad
 Q=\begin{pmatrix}0&0\\0&2W D_T W^\top\end{pmatrix}.
$$
$A$ 的本征值全在开左半平面。系统有唯一的平稳律，是中心 Gaussian，其协方差
$$
 C=\int_0^\infty e^{As}Qe^{A^\top s}\,ds,\qquad
 AC+CA^\top+Q=0. \tag{26.2}
$$
若 $T_L=T_R=T$，则有 $C=T\,\operatorname{diag}(K^{-1},I)$，还原平衡涨落。

**证明。** 对复本征模 $(q,p)$，令其本征值为 $\lambda$。在相应指数解上，能量 $q^*Kq+p^*p$ 的变化率一方面为 $2\operatorname{Re}\lambda$ 乘能量，另一方面按确定性方程是 $-2p^*\Gamma p$。故 $\operatorname{Re}\lambda\le0$。若 $\lambda=0$，则 $p=0,Kq=0$，矛盾。其余虚轴模态需 $p_1=p_n=0$，又由 $p=\lambda q$ 有 $q_1=0$。此时第一行的本征方程给 $-\kappa_1 q_2=0$，逐行类推得全部 $q_j=0$，仍矛盾。这一步用了链连通，不是仅见 $\Gamma$ 非负就宣布严格稳定。

负实部保证矩阵半群指数衰减，故线性方程的初值项 $e^{At}X(0)$ 趋于零，噪声卷积的协方差趋于所写积分，给出唯一平稳 Gaussian。对被积式积分求导可得 Lyapunov 方程；其齐次方程的解 $D$ 若存在，则 $e^{At}D e^{A^\top t}$ 恒为 $D$ 而又趋于零，所以协方差解唯一。等温时将 $T\,\operatorname{diag}(K^{-1},I)$ 代回，非对角块相消，右下阻尼块 $-2T\Gamma$ 与 $Q$ 匹配。$\square$

因为 $Q$ 随两端温度线性变化，协方差也同样线性。比如令 $T_{\min},T_{\max}$ 为两浴温度的最小和最大值，积分式立即给
$$
 T_{\min}\operatorname{diag}(K^{-1},I)\preceq C
 \preceq T_{\max}\operatorname{diag}(K^{-1},I).
$$
这里 $\preceq$ 指差为半正定矩阵。不用先知道稳态热流怎样走，就能量出内部动量方差不会越出两个热浴温度的范围。

## 3　穿过哪条弹簧测，结果必须一样

把每根相邻弹簧的能量分一半给左右端点；于是第 $j$ 点的局部能量为其动能、固定势能和两侧半弹簧势能之和。边 $j$ 向右的瞬时机械能流是
$$
 j_j(q,p)=-\frac{\kappa_j}{2}(q_{j+1}-q_j)(p_j+p_{j+1}). \tag{26.3}
$$
例如第 $j$ 点来自右边弹簧的做功为 $\kappa_j(q_{j+1}-q_j)p_j$，配上半弹簧势能的变化率 $\tfrac{\kappa_j}{2}(q_{j+1}-q_j)(p_{j+1}-p_j)$，两项相加正是 $-j_j$。左侧得到 $+j_{j-1}$。因此内部局部能量变化是入流减出流。

两端还要加热浴交换。对 $\tfrac12p_1^2$ 用 Itô 公式，左浴漂移功率恰为 $\gamma_L(T_L-p_1^2)$：其中 $+\gamma_L T_L$ 来自动量二次变差，若只计算摩擦的确定性做功就会漏掉它。右端同样有 $\gamma_R(T_R-p_n^2)$。在稳态，每点平均能量的导数为零，所以
$$
 J=\mathbb E j_j=\gamma_L(T_L-\mathbb E p_1^2)
                  =\gamma_R(\mathbb E p_n^2-T_R)\qquad(1\le j<n). \tag{26.4}
$$
若 $T_L>T_R$，前述协方差夹界已经给 $J\ge0$；[下一章](27_harmonic_heat_transmission_and_two_mass_bath_matching.md) 会用频率表达证明连通链中严格为正，并算出一个能当场核对的例子。历史上的边界热浴谐振晶体模型见 [Rieder、Lebowitz 与 Lieb](https://doi.org/10.1063/1.1705319)。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　不靠本征值公式，就是找不到不耗散的模态。** 对可能的非零纯虚本征值，用端点零动量和三对角递推证明矛盾。若把所有 $\nu_j$ 都取零，哪一步不再能排除零本征值？

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　把同温协方差逐块代回。** 直接算出平衡候选 $T\operatorname{diag}(K^{-1},I)$ 对应的 $AC+CA^\top$，说明热浴噪声方差率中的因子二是从哪里来的。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　为什么弹簧能流里两个速度作平均。** 在第 $j$ 点核对右弹簧的贡献；接着核对同一弹簧对第 $j+1$ 点局部能量的贡献。为何两项之和为零？

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　比较动量的温度上下界。** 用协方差积分式证明 $\mathbb E p_j^2$ 都落在 $[T_{\min},T_{\max}]$，无需预先求出 $C$ 的每个元素。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　如果把整个系统的能量相加。** 求模型的总能量的 Itô 微分。稳态时左、右热浴的平均注入率有什么关系？

</div>

[查看习题解答](SOLUTIONS.md#第二十六章)
