# 第一百七十一章 有线性等式的半正定中央路径是否存在

实际半正定问题经常规定矩阵的迹，或指定若干元素的线性组合。因此正定近似不仅要满足乘积目标，还必须停留在一个仿射切片中。这个切片可能无界，而矩阵逆又会在它的正定边缘发散；不能直接在整个闭半正定集上运用障碍方程的收缩论证。若切片中有一个严格正定点，可以先在有界且远离奇异的区域求解，再用这个参考点证明解不碰到人为边界。这样也能够在非势的强单调场下建立中央路径。

## 171.1 加上线性等式后的站立条件

记 $V=\mathbb S^n$（$n\ge1$）为 Frobenius 内积空间，$E=\mathbb R^p$（$p\ge0$）为欧氏空间。取满射线性映射 $\mathcal B:V\to E$、其内积伴随 $\mathcal B^*:E\to V$，固定 $c\in E$。定义

$$
C=\{X\succeq0:\mathcal B X=c\},\qquad C^\circ_+=\{X\succ0:\mathcal B X=c\}.
$$

以下假设存在已知 $\overline X\in C^\circ_+$；这个假设比 $C$ 非空强。零维 $E$ 时等式没有实际约束、乘子为零。取全局 $m$-强单调及 $L$-Lipschitz 的 $F:V\to V$，$0<m\le L$，参数 $\beta\in V$。原 VI 为 $X_*\in C$ 且 $\langle F(X_*)-\beta,Z-X_*\rangle\ge0$ 对每个 $Z\in C$；由第147章在非空闭凸集上的论证，它存在唯一解。

固定 $\tau>0$，在严格正定域定义 $H_\tau(X)=F(X)-\beta-\tau^2X^{-1}$。令 $K=\ker\mathcal B$。所求中央点在 $C^\circ_+$，满足

$$
\langle H_\tau(X),U\rangle=0\quad(U\in K).
$$

这就是相对仿射切片的站立条件（每个 $U\in K$ 的充分小正负步均保持等式和正定）。因为 $(\ker\mathcal B)^\perp=\operatorname{ran}\mathcal B^*$（包含关系来自伴随，维数由有限维秩定理），它等价于存在 $\lambda\in E$ 使

$$
F(X)-\beta+\mathcal B^*\lambda-Y=0,\qquad
Y=\tau^2X^{-1},\quad \mathcal B X=c.
$$

满射性给 $\mathcal B^*$ 单射，所以给定 $X$ 时乘子若存在即唯一。这里没有把 $F$ 假定为某个标量函数的梯度，并不需要借助最优化问题的 KKT 充分条件来证明存在性。

## 171.2 用严格可行参考点排除逃向两个边界

**定理（仿射切片的正定中央解）。** 在上述假设下，对每个 $\tau>0$，存在唯一 $(X_\tau,Y_\tau,\lambda_\tau)$ 满足 $X_\tau,Y_\tau\succ0$、$\mathcal B X_\tau=c$、$F(X_\tau)-\beta+\mathcal B^*\lambda_\tau-Y_\tau=0$、$X_\tau Y_\tau=\tau^2 I$。

**证明。** 由第168章矩阵逆的单调性，$H_\tau$ 在正定域是 $m$-强单调。为构造解，令 $\overline X\succeq\gamma I$，其中 $\gamma>0$，并先记

$$
M=\|H_\tau(\overline X)\|_F/m,\qquad
B_0=n\tau^2+M\bigl(\|F(\overline X)-\beta\|_F+LM\bigr).
$$

这里 $B_0>0$ 因为 $\tau>0,n\ge1$。任选 $R>M$ 及 $0<\epsilon<\min(\gamma,\gamma\tau^2/B_0)$。在非空闭凸集

$$
C_{\epsilon,R}=\{X:\mathcal B X=c,\ X\succeq\epsilon I,\ \|X-\overline X\|_F\le R\}
$$

上解 $H_\tau$ 的 VI。此 VI 良定：矩阵逆在集合上 Lipschitz，因为 $X^{-1}-Y^{-1}=X^{-1}(Y-X)Y^{-1}$ 的 Frobenius 范数至多 $\epsilon^{-2}\|X-Y\|_F$；故 $H_\tau$ 在集合上的 Lipschitz 常数至多 $L+\tau^2/\epsilon^2$。使用充分小正步长 $s<2m/(L+\tau^2/\epsilon^2)^2$，投影迭代在该闭凸集上为收缩（第147章的平方与投影非扩张论证只需在集合中的点对成立），由相邻差几何级数得到唯一 VI 解 $X$。

现在用参考点 $\overline X$ 测试这个 VI。强单调性给

$$
m\|X-\overline X\|_F^2
\le\langle H_\tau(X)-H_\tau(\overline X),X-\overline X\rangle
\le-\langle H_\tau(\overline X),X-\overline X\rangle
\le m M\|X-\overline X\|_F .
$$

因而 $\|X-\overline X\|_F\le M<R$，没有触及人为的外半径边界。再次展开同一 VI 测试，得

$$
\tau^2\operatorname{tr}(X^{-1}\overline X)
\le n\tau^2+\langle F(X)-\beta,\overline X-X\rangle
\le B_0 .
$$

最后一步是前面距离界与 $F$ 的 Lipschitz 界。因为 $X^{-1}\succ0$、$\overline X-\gamma I\succeq0$，有 $\operatorname{tr}(X^{-1}\overline X)\ge\gamma\operatorname{tr}(X^{-1})\ge\gamma/\lambda_{\min}(X)$。于是 $\lambda_{\min}(X)\ge\gamma\tau^2/B_0>\epsilon$，不会触及另一个人为边界。

所以对任意 $U\in K$，$X$ 的充分小正步与负步都属于 $C_{\epsilon,R}$。分别在两个方向测试 VI 得 $\langle H_\tau(X),U\rangle=0$，即为所需中央站立条件。由第171.1节可构造乘子。若 $X,X'$ 都是中央解，则 $X-X'\in K$，两个站立条件给 $\langle H_\tau(X)-H_\tau(X'),X-X'\rangle=0$，强单调性要求 $X=X'$；继而逆矩阵确定 $Y$、满射性确定 $\lambda$，故完整三元组唯一。证毕。

这个构造允许原可行集无界；边界未被碰到的结论来自严格可行参考点，而不是由问题维数有限自动得出。若仿射切片没有正定点，原 VI 仍可能完全可解，但此处所构造的中央路径会失去定义域。

## 171.3 不必先求原问题的乘子就有距离证书

中央方程的乘子与原问题的未知乘子不同。幸好为了估计可行变量误差，根本不需要先构造原最优解的法向乘子。

令 $\Delta=X_\tau-X_*$，两个点同属仿射切片，所以 $\mathcal B\Delta=0$。强单调性和原 VI 测试给

$$
\begin{aligned}
m\|\Delta\|_F^2
&\le\langle F(X_\tau)-F(X_*),\Delta\rangle\\
&\le\langle F(X_\tau)-\beta,\Delta\rangle\\
&=\langle Y_\tau-\mathcal B^*\lambda_\tau,\Delta\rangle\\
&=n\tau^2-\langle Y_\tau,X_*\rangle\le n\tau^2 .
\end{aligned}
$$

末尾使用 $X_\tau Y_\tau=\tau^2 I$、$Y_\tau,X_*$ 半正定。乘子消掉是因为等式可行差在 $\ker\mathcal B$ 内。于是 $\|X_\tau-X_*\|_F\le\sqrt{n/m}\,\tau$。这和无等式情形的原变量误差率一致，虽然中央解的方程不同。

例如取 $n=2$、$\mathcal B X=\operatorname{tr}X,c=2$、$F(X)=X$、$\beta=0$。$\overline X=I$ 严格可行，中央解为 $X_\tau=I,Y_\tau=\tau^2 I,\lambda_\tau=\tau^2-1$，直接满足三条方程。原解也为 $I$，因为对每个可行 $Z$，$\langle I,Z-I\rangle=\operatorname{tr}(Z)-2=0$。这个例子中平滑改变了补变量和乘子，却没有使原变量偏离原解。

## 习题

<div data-mb-exercise="ch171-ex01">

证明满射 $\mathcal B$ 下 $\mathcal B\mathcal B^*:E\to E$ 正定可逆，并用它写出已知 $X,Y$ 满足中央站立条件时乘子 $\lambda$ 的显式公式。说明当 $E$ 为零维时公式怎样理解。

</div>

<div data-mb-exercise="ch171-ex02">

取 $\mathcal B X=\operatorname{tr}X,c=3$、$n=2$、$F(X)=2X$、$\beta=0$。求原解和每个 $\tau>0$ 的中央解及乘子，核对严格可行参考点存在。

</div>

<div data-mb-exercise="ch171-ex03">

令 $\mathcal B X=X_{11}$、$c=0$、$n=2$。证明半正定切片非空但没有正定点，并说明原 VI 在强单调场下仍可有唯一解，而题设形式的中央路径不存在。

</div>

<div data-mb-exercise="ch171-ex04">

在第171.2节的构造中，若 $H_\tau(\overline X)=0$，证明得到的区域 VI 解必然就是 $\overline X$。再说明此时乘子为什么为零；是否需要额外要求 $\overline X$ 为切片内某个势函数的驻点？

</div>

<div data-mb-exercise="ch171-ex05">

设已经得到严格正定且仿射可行的试点 $X$、半正定矩阵 $Y$ 和任意 $\lambda$，残差 $r_d=F(X)-\beta+\mathcal B^*\lambda-Y$，并已认证 $\operatorname{tr}(XY)\le B_1$。证明 $\|X-X_*\|_F$ 不超过 $(\|r_d\|_F+\sqrt{\|r_d\|_F^2+4mB_1})/(2m)$。不要求 $XY$ 恰为标量矩阵。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十一章)
