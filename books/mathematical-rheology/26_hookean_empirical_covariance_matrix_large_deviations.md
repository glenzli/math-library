# 第二十六章　整张构象张量偏离平衡，怎样计算概率代价

一根链较长时的总平方构象偏大，可以由许多不同张量造成：所有方向都稍长一些，或只沿某个方向特别长。在材料应力的读数里，这两种变化不同。[上一章](25_hookean_conformation_time_mean_large_deviations.md)给了迹的长时概率指数；本章保留全部方向和交叉项，找出一个指定正定构象矩阵的长时指数。

## 26.1　对称矩阵参数与构象读数

沿用无量纲时间的 $d$ 维平衡 Hookean 模型，$d$ 是固定正整数：
$$
        dX_t=-X_t\,dt+\sqrt2\,dW_t,\qquad X_0\sim N(0,I_d),
        \qquad M_T=\frac1T\int_0^T X_tX_t^\mathsf T\,dt,\quad T>0 .
$$
$W_t$ 是独立于初态的标准 $d$ 维布朗运动。这是非中心二阶矩，未扣除同一个样本窗的均值。用 $\langle Q,M\rangle=\operatorname{tr}(QM)$ 作为实对称矩阵空间的内积，用 $\|\cdot\|_{\mathrm F}$ 表示对应范数。对任意对称 $Q$，$T\langle Q,M_T\rangle$ 恰为二次构象读数 $\int X_t^\mathsf TQX_t\,dt$。令
$$
    \mathcal D=\{Q\in \operatorname{Sym}_d:I_d-4Q\succ0\},\qquad
    Z_T(Q)=\mathbb E e^{T\langle Q,M_T\rangle}.
$$
若 $Q\in\mathcal D$，正交对角化不改变原过程的联合分布，[第二十四章](24_hookean_quadratic_time_integral_and_riccati_transform.md)的乘积式说明 $Z_T(Q)<\infty$，且
$$
    \Lambda(Q)=\lim_{T\to\infty}T^{-1}\log Z_T(Q)
         =\frac12\operatorname{tr}[I_d-(I_d-4Q)^{1/2}].
 \tag{26.1}
$$
矩阵平方根总取唯一正定根。$\Lambda$ 在 $\mathcal D$ 上凸：Hölder 不等式给每个 $T^{-1}\log Z_T$ 的凸性，再在凸域内取点态极限即可。

**引理 26.1（变换率的矩阵导数）。** 对 $Q\in\mathcal D$ 及任意 $H\in\operatorname{Sym}_d$，
$$
                     d\Lambda(Q)[H]=\operatorname{tr}[(I_d-4Q)^{-1/2}H] .
 \tag{26.2}
$$

**证明。** 记 $B=(I_d-4Q)^{1/2}$。对正定对称 $B$，线性算子 $U\mapsto BU+UB$ 在对称空间可逆：在 $B$ 的特征基下，它把第 $(i,j)$ 元乘以两个正特征值之和。故有限维隐函数定理说明正定根在局部可微，导数 $U$ 满足 $BU+UB=-4H$。左乘 $B^{-1}$ 后取迹，得到 $2\operatorname{tr}U=-4\operatorname{tr}(B^{-1}H)$。代入 (26.1) 即得结论，过程中没有假定 $Q$ 与 $H$ 可交换。$\square$

## 26.2　正定目标的最优倾斜与奇异边界

对正定目标矩阵 $M$，方程 $\nabla\Lambda(Q)=M$ 唯一给出
$$
                        Q_M=\tfrac14(I_d-M^{-2}).
$$
它属于 $\mathcal D$。因 $\Lambda$ 凸可微，沿着 $Q_M$ 到任意 $Q\in\mathcal D$ 的线段作一维凸性估计，有
$\Lambda(Q)\ge\Lambda(Q_M)+\langle M,Q-Q_M\rangle$。因而在 $\mathcal D$ 内，$\langle Q,M\rangle-\Lambda(Q)$ 在 $Q_M$ 处达到最大值。代入并化简得到
$$
        I(M)=\sup_{Q\in\mathcal D}[\langle Q,M\rangle-\Lambda(Q)]
             =
        \begin{cases}
          \dfrac14\operatorname{tr}(M+M^{-1}-2I_d),& M\succ0,\\
          +\infty,& M\not\succ0 .
        \end{cases}
 \tag{26.3}
$$
为核对第二行，取单位向量 $v$ 使 $v^\mathsf TMv\le0$，令 $Q=-a vv^\mathsf T$，$a>0$。配对非负，而 $\Lambda(Q)=(1-\sqrt{1+4a})/2\to-\infty$。这也覆盖半正定但有零特征值的情形。率函数在正定锥内由特征值 $\lambda_j$ 的非负项 $(\lambda_j+\lambda_j^{-1}-2)/4$ 求和，因此只在 $M=I_d$ 为零；每一项限制所在特征值远离零和正无穷，故有限次水平集紧。

**定理 26.2（构象张量的长窗大偏差）。** 对任意开集 $G\subset\operatorname{Sym}_d$ 和闭集 $F\subset\operatorname{Sym}_d$，有
$$
 \liminf_{T\to\infty}\frac1T\log\Pr(M_T\in G)\ge-\inf_G I,\qquad
 \limsup_{T\to\infty}\frac1T\log\Pr(M_T\in F)\le-\inf_F I .
 \tag{26.4}
$$

**证明。** 若 $M\succ0$，取 $Q=Q_M$ 并以 $e^{T\langle Q,M_T\rangle}/Z_T(Q)$ 加权原概率。在此新测度下，任取单位方向 $H$ 和 $\eta>0$，对 $\langle H,M_T-M\rangle\ge\eta$ 用参数 $Q+hH$ 作指数 Markov 界。其对数上极限至多
$$
       \Lambda(Q+hH)-\Lambda(Q)-h\langle H,M\rangle-h\eta ,
$$
在 $h>0$ 充分小时严格为负。反向使用 $-H$ 同样。对有限正交基中的每个方向运用该界，便知新测度下 $M_T$ 落入任意固定的 $M$ 邻域的概率趋于一。对半径 $\delta$ 的球还原原概率时，指数权重下界为 $Z_T(Q)e^{-T(\langle Q,M\rangle+\delta\|Q\|_{\mathrm F})}$。球包含于 $G$ 时先取下极限、再令 $\delta\downarrow0$，得到 $-I(M)$。遍历 $G$ 中的正定点即得下界；若无正定点，下界为负无穷。

对任意目标（包括奇异矩阵），给定 $L<\inf_F I$，可在每个 $M\in F$ 选择 $Q\in\mathcal D$ 使 $\langle Q,M\rangle-\Lambda(Q)>L$。同一线性配对在充分小的邻域仍满足该不等式且有正余量，故这个邻域的概率上指数至多 $-L$。截在球内的闭集紧，可取有限这样的邻域覆盖。球外则用 $M_T$ 半正定蕴含 $\|M_T\|_{\mathrm F}\le\operatorname{tr}(M_T)$；取任意固定 $q\in(0,1/4)$，有
$$
     \limsup_T T^{-1}\log\Pr(\|M_T\|_{\mathrm F}>R)
                              \le\Lambda(qI_d)-qR .
$$
取 $R$ 充分大使该上界小于 $-L$ 后合并有限覆盖与外侧概率，再让 $L$ 上升至 $\inf_F I$（或任意大），即得上界。$\square$

**算例：总量不变而方向失衡。** 在二维中，$M=\operatorname{diag}(3/2,1/2)$ 与 $I_2$ 的迹皆为二；但前者的率为 $\tfrac14(2+2/3+2-4)=1/6$，后者为零。若方案只测总量，就看不见该方向失衡。相比之下，对给定迹 $z>0$ 允许自由选正定矩阵时，Cauchy–Schwarz 给 $\operatorname{tr}(M^{-1})\ge d^2/z$，等号只在所有特征值都是 $z/d$ 时成立。因此最省代价的取向无偏分配正是 $M=(z/d)I_d$，所给迹的率回到 第二十五章第 25.4 节中的 $(z+d^2/z-2d)/4$。为看清一个矩阵倾斜为何选中协方差 $M$，[下一章](27_hookean_driven_ou_and_boundary_marginals.md)会构造在窗内占优的动力过程。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　交换轴不改变代价。** 取 $M=U\operatorname{diag}(2,1/2)U^\mathsf T$，其中 $U$ 为任意实二维正交矩阵，求 $I(M)$ 和 $Q_M$，说明旋转后的非对角成分怎样进入最优参数。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　接近平衡点时的二次率。** 令 $M=I_d+E$，$E$ 对称且 $\|E\|_{\mathrm F}<1/2$，证明 $I(M)=\operatorname{tr}(E^2)/4+O(\|E\|_{\mathrm F}^3)$。把对角项和独立的上三角项分别写出。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　有限代价怎样排除细长塌缩。** 若 $I(M)\le L<\infty$ 且 $L\ge0$，求只依赖 $L$ 的特征值上下界。说明该界如何给率函数次水平集的紧性。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　对角读数正常，交叉读数不一定。** 取 $M_{11}=M_{22}=1$、$M_{12}=M_{21}=r$，求有限率的条件和 $I(M)$，比较 $r\to0$ 与 $|r|\uparrow1$ 两个情形。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　窗口狭窄时的局部概率。** 对给定 $M\succ0$，证明充分小的 $\delta>0$ 下开球概率的 $T^{-1}\log$ 极限存在，并在 $\delta\downarrow0$ 时趋于 $-I(M)$。

</div>

[查看习题解答](SOLUTIONS.md#第二十六章)
