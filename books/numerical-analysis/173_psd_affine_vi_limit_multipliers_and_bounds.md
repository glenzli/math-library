# 第一百七十三章 从中央路径恢复原问题的乘子

中央路径已经证明了原始变量会收敛，但实际计算还经常关心等式约束的反作用量，以及哪些方向的补矩阵在极限中变成零。仅由原始变量收敛，不会推出等式乘子或补变量收敛；乘子可能有多个合法值。严格可行参考点还提供了一种额外能力：它能把正定补矩阵的迹限制在有限范围内。由此可以从中央路径提取属于原问题的乘子，并事先估计它们的量级，而不需要把向量场积分为势函数。

## 173.1 原问题的互补证书

沿用[第171章](171_affine_constrained_psd_barrier_existence.md)的空间 $V=\mathbb S^n$（$n\ge1$）、Frobenius 内积、$E=\mathbb R^p$（$p\ge0$），满射 $\mathcal B:V\to E$ 与内积伴随 $\mathcal B^*$。设 $C=\{X\succeq0:\mathcal B X=c\}$，存在严格可行参考点 $\overline X\succeq\gamma I$（$\gamma>0,\mathcal B\overline X=c$）。场 $F:V\to V$ 全局 $m$-强单调、$L$-Lipschitz、$0<m\le L$，给定 $\beta\in V$。记原 VI 的唯一解为 $X_*$。

如果找到 $Y_*\succeq0,\lambda_*\in E$，使

$$
Y_*=F(X_*)-\beta+\mathcal B^*\lambda_*,
\qquad \langle X_*,Y_*\rangle=0,
$$

则确实是原问题的互补证书：对任意 $X\in C$，内积 $\langle F(X_*)-\beta,X-X_*\rangle=\langle Y_*,X-X_*\rangle$（因 $\mathcal B(X-X_*)=0$），后者等于 $\langle Y_*,X\rangle\ge0$。如果尚未证明原问题的乘子存在，只能把这个证书当成充分条件，不能直接反用。因此下面要由中央路径证明，在严格可行假设下它也是可以找到的证书。

## 173.2 正定参考点把中央乘子限制在有界区域

对于每个 $\tau>0$，第171章已给中央解 $X_\tau,Y_\tau\succ0,\lambda_\tau$，满足 $\mathcal B X_\tau=c$、$Y_\tau=F(X_\tau)-\beta+\mathcal B^*\lambda_\tau$、$X_\tau Y_\tau=\tau^2 I$，[该章](171_affine_constrained_psd_barrier_existence.md)的距离界为 $\|X_\tau-X_*\|_F\le\sqrt{n/m}\,\tau$。

先由原 VI 对 $\overline X$ 的测试，有

$$
m\|X_*-\overline X\|_F^2\le
\langle F(X_*)-F(\overline X),X_*-\overline X\rangle
\le-\langle F(\overline X)-\beta,X_*-\overline X\rangle .
$$

因而若定义 $R_0=\|F(\overline X)-\beta\|_F/m$，就有 $\|X_*-\overline X\|_F\le R_0$。当距离为零不必除法，否则直接应用 Cauchy–Schwarz。

取固定 $\tau_0>0$ 而 $0<\tau\le\tau_0$，定义

$$
R=R_0+\sqrt{n/m}\,\tau_0,\qquad B=\|F(\overline X)-\beta\|_F+LR.
$$

由上两个距离界，$\|X_\tau-\overline X\|_F\le R$、$\|F(X_\tau)-\beta\|_F\le B$。利用平衡与等式可行差，

$$
\begin{aligned}
\langle \overline X,Y_\tau\rangle
&=\langle X_\tau,Y_\tau\rangle
+\langle \overline X-X_\tau,F(X_\tau)-\beta+\mathcal B^*\lambda_\tau\rangle\\
&=n\tau^2+\langle \overline X-X_\tau,F(X_\tau)-\beta\rangle\\
&\le n\tau_0^2+RB.
\end{aligned}
$$

而 $\overline X\succeq\gamma I$、$Y_\tau\succeq0$ 给 $\gamma\operatorname{tr}(Y_\tau)\le\langle \overline X,Y_\tau\rangle$，且非负特征值的平方和开根不超过其和。因此有统一补变量上界

$$
\|Y_\tau\|_F\le \frac{n\tau_0^2+RB}{\gamma}.
$$

若 $p\ge1$，满射性给 $\mathcal B^*$ 的一个已知正下界 $\sigma>0$，使 $\|\mathcal B^*l\|_F\ge\sigma\|l\|$ 对所有 $l\in E$（例如在单位球面上取其范数的最小值，由紧性和单射性得正）。从平衡关系，

$$
\|\lambda_\tau\|\le\sigma^{-1}\bigl(\|Y_\tau\|_F+\|F(X_\tau)-\beta\|_F\bigr),
$$

所以乘子也一致有界。若 $p=0$，乘子空间没有非零元素，上述乘子估计不需写。严格可行参考点的重要性，在于它使一个内积上界转换为所有非负特征值的统一迹上界。

## 173.3 极限存在的含义与唯一性

**定理（原问题的乘子存在及可证上界）。** 在本章假设下，有 $Y_*\succeq0,\lambda_*\in E$ 组成原 VI 的互补证书。记 $B_*=\|F(\overline X)-\beta\|_F+L R_0$，则每个原 VI 互补证书中的补矩阵都满足 $\|Y_*\|_F\le R_0B_*/\gamma$；若 $p\ge1$，乘子满足

$$
\|\lambda_*\|\le \frac{R_0B_*/\gamma+B_*}{\sigma}.
$$

**证明。** 取 $\tau_k\downarrow0$，第173.2节的有界性和有限维性给一个子列，使 $(Y_{\tau_k},\lambda_{\tau_k})$ 收敛到 $(Y_*,\lambda_*)$。由于 $X_{\tau_k}\to X_*$、半正定锥闭、$F$ 连续、乘积连续，沿此子列有 $Y_*\succeq0$、$Y_*=F(X_*)-\beta+\mathcal B^*\lambda_*$、$X_*Y_*=0$。所以确实给出原 VI 互补证书。若另取任一这样的证书，参考点与原解的可行差同样消去乘子，且原互补迹为0，故

$$
\langle \overline X,Y_*\rangle=\langle\overline X-X_*,F(X_*)-\beta\rangle
\le R_0 B_* .
$$

再用参考点的正下界、补矩阵迹和 $\mathcal B^*$ 范数下界，推导上面两条估计。证毕。

如果原乘子不唯一，不能仅从前面的证明断言中央乘子选中了哪个。如果原乘子唯一，补矩阵也由平衡关系唯一；由于中央变量有界且每个聚点都是这个唯一证书，整个三元组才有保证趋于该证书。即使乘子不唯一，中央乘子到原乘子集合的距离仍趋0：否则有远离该集合的有界子列，取收敛子列便得到一个属于集合的极限，矛盾。

## 173.4 满射等式也可能得到多个合法乘子

设 $n=3$，$\mathcal B X=(\operatorname{tr}X,X_{22}-X_{33})^T$、$c=(1,0)^T$。$\mathcal B$ 满射，两条等式在对角矩阵上就能独立实现；$\overline X=I/3$ 严格可行。取 $F(X)=X+\operatorname{diag}(-1,1,1)$、$\beta=0$。试点 $X_*=\operatorname{diag}(1,0,0)$ 仿射可行且半正定，场值为 $\operatorname{diag}(0,1,1)$。伴随的作用为 $\mathcal B^*\lambda=\lambda_1 I+\lambda_2\operatorname{diag}(0,1,-1)$。任取 $\lambda_1=0$、$-1\le\lambda_2\le1$，补矩阵

$$
Y_*=\operatorname{diag}(0,1+\lambda_2,1-\lambda_2)
$$

均半正定且与 $X_*$ 互补。这些证书通过第173.1节的充分性检查，所以 $X_*$ 确为原 VI 唯一解；但等式乘子有一整段选择。满射性只保证给定 $Y_*$ 后乘子唯一，不保证与 $X_*$ 互补的 $Y_*$ 唯一。

## 习题

<div data-mb-exercise="ch173-ex01">

证明对两个半正定矩阵 $X,Y$，$\operatorname{tr}(XY)=0$ 当且仅当 $XY=0$。利用这一结论与第173.1节的测试，说明半正定乘积条件怎样认证原 VI 解。

</div>

<div data-mb-exercise="ch173-ex02">

在第173.4节的非唯一乘子例子中，证明所列出的 $\lambda_1=0,\lambda_2\in[-1,1]$ 实际是全部原乘子。直接核对严格可行参考点与 $\mathcal B$ 的满射性。

</div>

<div data-mb-exercise="ch173-ex03">

若原解 $X_*\succ0$，证明原乘子唯一。更一般地，证明以下条件也足以保证唯一性：对 $l\in E$ 若 $(\mathcal B^*l)X_*=0$，则 $l=0$。这里不要求该条件是必要的。

</div>

<div data-mb-exercise="ch173-ex04">

取 $n=2,\mathcal B X=\operatorname{tr}X,c=2,F(X)=X$、$\beta=0$，参考点 $\overline X=I$。算出正文的 $R_0,\gamma,\sigma,B_*$（令 $\sigma$ 取最佳常数），并给出原乘子范数的上界。与第171章得到的实际原乘子比较。

</div>

<div data-mb-exercise="ch173-ex05">

在相同假设下，证明若 $F(\overline X)=\beta$，则参考点就是原 VI 解，并且所有原补变量和原乘子均为0。如果 $F(\overline X)-\beta$ 只很小不是0，正文哪些常数给出了定量版本？

</div>

[本章习题解答](SOLUTIONS.md#第一百七十三章)
