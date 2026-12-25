# 第一百七十二章 等式约束下的鞍点校正与保可行短步

矩阵中央路径上若还带有线性等式，每次方向都必须落在等式的零空间。若只求出原来的锥方向，再把它投影回线性约束，互补方程的线性消去就不再准确。正确做法是在同一个线性系统中保留乘子方向。强单调性为零空间上的校正提供唯一性；对原始–对偶短步，乘子项在关键内积中恰好被等式可行方向消去，所以一阶保护可以保持。

## 172.1 把等式放进校正系统

沿用[第171章](171_affine_constrained_psd_barrier_existence.md)的 $V=\mathbb S^n$、$E=\mathbb R^p$、满射 $\mathcal B$、内积伴随 $\mathcal B^*$、严格可行参考点及 $\mathcal B X=c$。设 $F(X)=\mathcal A X+b$，其中线性算子 $\mathcal A$ 具有强单调下界 $m>0$、算子范数上界 $L$。当前严格正定 $X,Y$ 与乘子 $\lambda$ 满足

$$
\mathcal B X=c,\qquad Y=F(X)-\beta+\mathcal B^*\lambda .
$$

按第169章求 $W\succ0$ 满足 $WYW=X$。对于新目标 $t'>0$，希望得到原始方向 $U$、补变量方向 $V_d$、乘子方向 $l$，要求 $\mathcal B U=0,V_d=\mathcal A U+\mathcal B^*l$，而冻结缩放的互补线性方程仍是 $V_d+W^{-1}UW^{-1}=t'X^{-1}-Y$。消去 $V_d$ 后，得到鞍点形式

$$
H U+\mathcal B^*l=r,\qquad
\mathcal B U=0,\qquad H=\mathcal A+\mathcal T_W,\quad
\mathcal T_W(U)=W^{-1}UW^{-1},\quad r=t'X^{-1}-Y .
$$

$H$ 的强单调下界至少为 $m$，这因为 $\mathcal T_W$ 自伴正定。注意 $H$ 本身未必自伴，即使 $\mathcal B$ 是线性的。

**定理（校正系统唯一可解）。** 对任何 $r\in V$，上述鞍点系统有唯一解 $U,l$，且 $\|U\|_F\le\|r\|_F/m$。

**证明。** 记 $K=\ker\mathcal B$、$P_K$ 为到 $K$ 的正交投影。先在 $K$ 上解 $(P_KH|_K)U=P_Kr$。因对 $U\in K$，$\langle U,P_KH U\rangle=\langle U,H U\rangle\ge m\|U\|_F^2$，有限维方阵在 $K$ 上可逆（若 $K=\{0\}$，唯一解就是0）。同一不等式给 $\|U\|_F\le\|r\|_F/m$。所得 $r-HU$ 在 $K^\perp=\operatorname{ran}\mathcal B^*$，故存在唯一 $l$ 使 $\mathcal B^*l=r-HU$，因为 $\mathcal B^*$ 单射。反过来任意鞍点系统解的 $U$ 必满足这个零空间方程，再由单射性唯一确定 $l$。证毕。

若可以较廉价地应用 $H^{-1}$，另一种方法是消掉原始变量。对 $p\ge1$ 时的乘子空间，令

$$
S=\mathcal B H^{-1}\mathcal B^*,\qquad S l=\mathcal B H^{-1}r,\qquad
U=H^{-1}(r-\mathcal B^*l).
$$

取 $\|H\|_{\mathrm{op}}\le\Lambda_H$，又因 $\mathcal B^*$ 单射且有限维，存在 $\sigma_B>0$ 使 $\|\mathcal B^*v\|_F\ge\sigma_B\|v\|$（在单位球面上取正最小值）。对 $u=H^{-1}\mathcal B^*v$，有

$$
\langle v,Sv\rangle=\langle\mathcal B^*v,u\rangle
=\langle Hu,u\rangle\ge m\|u\|_F^2
\ge\frac{m\sigma_B^2}{\Lambda_H^2}\|v\|^2 .
$$

因此乘子方程也可逆；但不一定对称。若 $p=0$，直接解 $HU=r$，不必引入这个 Schur 补。这个估计允许评估两种消元方式，而实际成本与 $\Lambda_H$、$\sigma_B$ 以及约束的秩结构有关。

## 172.2 乘子方向怎样被相对中央邻域吸收

取相对中央邻域

$$
\begin{aligned}
\mathcal N_\theta(t)=\{(X,Y,\lambda):\ &X,Y\succ0,\quad \mathcal B X=c,\\
&Y=F(X)-\beta+\mathcal B^*\lambda,\quad
\|X^{1/2}YX^{1/2}-tI\|_F\le\theta t\},
\end{aligned}
$$

其中 $t>0$、$0<\theta<1$。第171章给出的中央解保证集合非空。当前处于其中，设下一目标 $t'=(1-\delta)t$，用上一节的唯一方向更新 $X^+=X+U,Y^+=Y+V_d,\lambda^+=\lambda+l$。两条仿射关系自动保持，即 $\mathcal B X^+=c$、$Y^+=F(X^+)-\beta+\mathcal B^*\lambda^+$。

令 $R=W^{1/2},D=R^{-1}XR^{-1}=RYR$、$p_0=R^{-1}UR^{-1}$、$q_0=R V_d R$。缩放校正等式给 $p_0+q_0=t'D^{-1}-D$，而

$$
\langle p_0,q_0\rangle=\langle U,V_d\rangle
=\langle U,\mathcal AU\rangle+\langle\mathcal B U,l\rangle
\ge m\|U\|_F^2.
$$

最后乘子项恰因 $\mathcal B U=0$ 消去。因此[第170章](170_psd_short_step_symmetrized_residual_neighborhood.md)的方向平方和估计、正定性与迹平方估计原样成立：取 $\theta=1/4,\delta=1/(8\sqrt n)$，完整步保持正定，并且新谱残差至多 $3t/32\le t'/4$。加上仿射关系保持，说明整个三元组仍在下一尺度的邻域内。

对迭代点与原 VI 解 $X_*$ 的差 $\Delta=X^k-X_*$，利用可行性 $\mathcal B\Delta=0$，强单调性与原 VI 给

$$
m\|\Delta\|_F^2
\le\langle F(X^k)-\beta,\Delta\rangle
=\langle Y^k,\Delta\rangle
\le\operatorname{tr}(X^kY^k)
\le(n+\sqrt n/4)t_k,
$$

最后一步由相对谱邻域。由于 $t_k=t_0(1-\delta)^k$，第170章的外层步数上界继续成立，且仍不需要知道原 VI 的最优乘子。多了线性等式后，每个外层步需要付出零空间或 Schur 补求解的成本；但在精确算术与该初始化下，外层次数的证明没有增加一个取决于 $\mathcal B$ 的因子。

## 172.3 一个可以完全不移动原矩阵的校正

取 $n=2,\mathcal B X=\operatorname{tr}X,c=2,F(X)=X,\beta=0$。在 $t=1,X=Y=I,\lambda=0$，当前在精确中央路径上，$W=I,H=2I$（这里 $I$ 是 $V$ 上的恒等算子）。若取 $t'=1-\delta$，则右端 $r=-\delta I$，而 $K$ 是所有迹为零的对称矩阵，$P_Kr=0$。因而 $U=0$，乘子方向 $l=-\delta$，补变量方向 $V_d=-\delta I$。完整步给 $X^+=I,Y^+=(1-\delta)I,\lambda^+=-\delta$，恰在新中央路径上。若先在无等式情形单独计算原始方向，会得到一个负的恒等矩阵方向并破坏迹等式；这个例子具体说明为何乘子不能在事后才加入。

## 习题

<div data-mb-exercise="ch172-ex01">

取 $n=2,\mathcal B X=\operatorname{tr}X$。若 $H$ 是乘 $h>0$ 的线性算子，求 Schur 补 $S$、乘子 $l$ 与 $U$ 对任意右端 $r\in\mathbb S^2$ 的解公式。验证它与零空间投影法一致。

</div>

<div data-mb-exercise="ch172-ex02">

对第172.3节的模型，从任意正的中央目标 $t$ 开始，此时 $X=I,Y=tI,\lambda=t-1$。当目标改成 $t'$ 时求方向，并验证一次完整步仍精确到新中央点。

</div>

<div data-mb-exercise="ch172-ex03">

取 $n=2,\mathcal B X=\operatorname{tr}X,c=2,\mathcal A=I$，中央目标 $t=1$、$X=\operatorname{diag}(5/4,3/4)$、$Y=X^{-1}$、$\lambda=0$，设 $b=Y-X,\beta=0$。对新目标 $t'=1-\delta$ 求 $U=\operatorname{diag}(u,-u)$ 与乘子方向 $l$，并核对补变量方向满足新的仿射平衡。

</div>

<div data-mb-exercise="ch172-ex04">

若方向只近似满足等式 $\mathcal B U=0$，而 $V_d=\mathcal A U+\mathcal B^*l$ 仍精确，写出缩放内积中的额外项。取 $n=2,\mathcal B X=\operatorname{tr}X,\mathcal A=I,U=I,l=-2$，说明该额外项可以使缩放内积变负。

</div>

<div data-mb-exercise="ch172-ex05">

假定当前在 $\mathcal N_{1/4}(t)$，以内层近似求解构造 $U,l$，但始终强制 $\mathcal B U=0,V_d=\mathcal A U+\mathcal B^*l$。记原鞍点系统的线性残差 $e=HU+\mathcal B^*l-r$。证明公共尺度方向和的误差恰为 $R e R$，给出一个只用 $\|e\|_F,\|W\|_2,t$ 的充分阈值，使第170章的近似短步证书仍适用。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十二章)
