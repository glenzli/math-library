# 第一百七十四章 等式略有误差的半正定点怎样修复和认证

数值求解器通常会交付一个几乎满足等式的半正定矩阵。等式残差虽小，直接做外推却可能越过半正定边界；先修正成严格的等式可行点，又可能引入负特征值。若已知有一个严格正定的参考点，可以将最小范数的等式校正和一次向内部的凸组合接在一起，证明实际输出可行并保留误差上界。另一方面，如果只想认证原数值点与真解的距离，也可以直接利用已知的原乘子界，不必先移动它。

## 174.1 最小范数等式修正及其代价

设 $V=\mathbb S^n$、$E=\mathbb R^p$、满射 $\mathcal B:V\to E$，给定 $c\in E$。沿用[第173章](173_psd_affine_vi_limit_multipliers_and_bounds.md)的假设，已知参考 $\overline X\succeq\gamma I$（$\gamma>0$）、$\mathcal B\overline X=c$，以及 $\mathcal B^*$ 的正下界 $\sigma>0$（若 $p=0$，忽略等式与乘子的有关数据）。对当前对称候选 $X$，记 $r_p=\mathcal B X-c$。当 $p\ge1$，定义

$$
U=-\mathcal B^*(\mathcal B\mathcal B^*)^{-1}r_p,\qquad Z=X+U .
$$

$\mathcal B\mathcal B^*$ 自伴正定，由满射性可逆，因此 $\mathcal B U=-r_p$，$Z$ 精确满足等式。又 $U\in(\ker\mathcal B)^\perp$，任意其它修正 $U'=U+K,\mathcal B K=0$ 都有 $\|U'\|_F^2=\|U\|_F^2+\|K\|_F^2$，故 $U$ 是唯一最小范数修正。

记 $w=(\mathcal B\mathcal B^*)^{-1}r_p$，则 $\|U\|_F=\|\mathcal B^*w\|_F\ge\sigma\|w\|$。同时 $\|U\|_F^2=\langle w,r_p\rangle\le\|w\|\|r_p\|$，所以 $\|U\|_F\le\|r_p\|/\sigma$（$\|U\|_F=0$ 时结论显然）。谱范数 $\|U\|_2$ 不大于这个 Frobenius 界。若 $p=0$，直接取 $U=0,Z=X$。

但即使 $X\succeq0$，$Z$ 也未必半正定；小的等式残差只说明修正距离小，不能证明修正方向不会穿过锥面。

## 174.2 向严格可行参考点移动一点即可恢复正性

设已有认证 $\lambda_{\min}(X)\ge-\epsilon$，其中 $\epsilon\ge0$；特别地对半正定候选可取 $\epsilon=0$。由上一节修正得 $Z=X+U$，对单位向量 $v$，

$$
v^T Z v=v^TXv+v^TUv\ge-\epsilon-\|U\|_2 .
$$

因此取任何可证明的 $\delta\ge0$ 使 $\delta\ge\epsilon+\|U\|_2$，就有 $Z\succeq-\delta I$。若已直接认证 $Z$ 的最小特征值，可以使用更小的 $\delta$。

**命题（有距离保证的可行修复）。** 设 $Z\succeq-\delta I$ 且 $\mathcal BZ=c$，取 $\alpha=\delta/(\gamma+\delta)$，定义

$$
X^\sharp=(1-\alpha)Z+\alpha\overline X.
$$

则 $X^\sharp\in C$，并且

$$
\|X^\sharp-X\|_F\le (1-\alpha)\|U\|_F+\alpha\|\overline X-X\|_F .
$$

若在相同的正性下界条件下选择 $\alpha'\in(\alpha,1]$，则对应的矩阵严格正定，仍满足等式，且距离界将 $\alpha$ 替换为 $\alpha'$ 即可。

**证明。** 由凸组合的线性性，$\mathcal B X^\sharp=c$；由半正定序的相加与非负缩放，

$$
X^\sharp\succeq\bigl(-(1-\alpha)\delta+\alpha\gamma\bigr)I=0 .
$$

$\alpha'$ 严格较大时，括号中的量严格正。最后 $X^\sharp-X=(1-\alpha)U+\alpha(\overline X-X)$，用三角不等式得到距离界。$\delta=0$ 时 $\alpha=0$，$Z$ 已半正定，可以不做任何移动。证毕。

若候选接近等式且本身半正定，可以用 $\delta=\|r_p\|/\sigma$。这样即使它原本在锥的边界上，也可用一个明确的回退量恢复精确可行性。若已判定 $Z\succeq0$，则直接取 $\alpha=0$，无需采用保守的估计。

## 174.3 只是数值误差认证时，不必先修正原候选

设 $F$ 全局 $m$-强单调、$L$-Lipschitz，$X_*$ 是原 VI 唯一解。由第173章，存在其互补证书 $Y_*\succeq0,\lambda_*$，且有已知的 $\|\lambda_*\|\le M_*$（可用其定理给出的参考点公式；若 $p=0$ 则取 $M_*=0$）。给定任意 $X\succeq0$、$Y\succeq0$ 及任意乘子 $\lambda$，不要求 $X$ 精确满足等式。定义

$$
r_d=F(X)-\beta+\mathcal B^*\lambda-Y,\quad r_p=\mathcal B X-c,\quad e=X-X_* .
$$

由强单调性，

$$
\begin{aligned}
m\|e\|_F^2
&\le\langle F(X)-F(X_*),e\rangle\\
&=\langle Y-Y_*,e\rangle-\langle\lambda-\lambda_*,r_p\rangle+\langle r_d,e\rangle\\
&\le \operatorname{tr}(XY)+(\|\lambda\|+M_*)\|r_p\|+\|r_d\|_F\|e\|_F .
\end{aligned}
$$

最后一行在补矩阵内积中用原解互补，丢掉来自 $X_*Y$ 和 $XY_*$ 的非负迹。故若记 $B_g=\operatorname{tr}(XY)+(\|\lambda\|+M_*)\|r_p\|\ge0$、$R=\|r_d\|_F$，则

$$
\|X-X_*\|_F\le\frac{R+\sqrt{R^2+4mB_g}}{2m}.
$$

这条直接证书允许等式不可行的半正定候选，却不能声称原候选精确可行。若既要交付可行矩阵又要给误差认证，可以采用前两节的 $X^\sharp$。若已证距离 $\|X^\sharp-X\|_F\le d$，保持原 $Y,\lambda$，则新平衡残差范数至多 $R+Ld$，新互补迹至多 $\operatorname{tr}(XY)+d\|Y\|_F$。在第171章的可行点误差认证中代入这两个上界即可。这时也可以直接重算新残差及新迹，使用实际数值的认证上界来避免传播保守误差。

## 174.4 两阶段修复为何不能互换顺序

取 $n=2,\mathcal B X=\operatorname{tr}X,c=1$，参考点 $\overline X=I/2$。候选 $X=\operatorname{diag}(0,2)$ 半正定，但迹比目标大1，最小范数等式修正是 $U=-I/2$（因 $\mathcal B^*\lambda=\lambda I$）。于是

$$
Z=\operatorname{diag}(-1/2,3/2).
$$

它已经具有正确迹，却不是半正定。取 $\gamma=1/2,\delta=1/2$，按公式 $\alpha=1/2$，修复得到 $X^\sharp=\operatorname{diag}(0,1)$，迹仍为1且半正定。若只对 $Z$ 做不带等式的谱投影，会变成 $\operatorname{diag}(0,3/2)$，迹又变回错误。这里的凸组合同时沿着保持等式的方向与提高最小特征值的方向走，避免了两种条件轮流破坏的情况。

## 习题

<div data-mb-exercise="ch174-ex01">

证明第174.1节的最小范数等式修正。再设 $\mathcal B X=\operatorname{tr}X$，推导修正公式及最佳 $\sigma$（相对 Frobenius 内积）。

</div>

<div data-mb-exercise="ch174-ex02">

在第174.4节的例子中，求所有能保持半正定的凸组合参数 $\alpha\in[0,1]$，并计算 $\alpha=1/2$ 时 $X^\sharp$ 与 $X$ 的实际 Frobenius 距离。再计算公式给出的距离上界并比较。

</div>

<div data-mb-exercise="ch174-ex03">

仍取 $n=2,\operatorname{tr}X=1,\overline X=I/2$，改用候选 $X=\operatorname{diag}(3/4,1/2)$。求等式修正并检查它是否已严格正定。说明为何直接使用实际最小特征值可以比依据残差的保守凸组合更好。

</div>

<div data-mb-exercise="ch174-ex04">

取 $n=2,\mathcal B X=\operatorname{tr}X,c=1,F(X)=X,\beta=0$。证明原解为 $X_*=I/2$，可取原乘子 $\lambda_*=-1/2$、补矩阵 $Y_*=0$。对近似候选 $X=I,Y=0,\lambda=-1$，求直接不可行误差证书（可用 $M_*=1/2$）和实际距离。

</div>

<div data-mb-exercise="ch174-ex05">

如果当前对称候选并不半正定，且已知 $X\succeq-\epsilon I$、$\|\mathcal B X-c\|\le\rho$，给出仅用 $\epsilon,\rho,\sigma,\gamma$ 的凸组合参数保证修复可行。若还希望严格正定，给出一种比临界混合参数稍大的具体选择并证明。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十四章)
