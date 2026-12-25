# 第一百七十章 非交换矩阵的短步：用对称残差控制中央邻域

上一章的冻结缩放使两个当前矩阵相同，可是在完整步之后，它们通常再次不交换。若直接展开两个更新矩阵的乘积，就会出现一个不对称的一阶余项，似乎无法做到短步法所需的二阶误差。真正用于半正定问题的中央邻域却是由一个对称正定矩阵的谱来定义的。通过一个迹平方恒等式，那个不对称余项不会破坏所需的范数上界；这样可以在不强制交换的情形下，建立同样随 $\sqrt n$ 控制的缩尺度次数。

## 170.1 谱残差不必等于非对称乘积残差

设 $P,Q\in\mathbb S^n$ 均正定，$t\in\mathbb R$，记 $R_0=PQ-tI$。由于 $PQ=P^{1/2}(P^{1/2}QP^{1/2})P^{-1/2}$，

$$
\|P^{1/2}QP^{1/2}-tI\|_F^2=\operatorname{tr}(R_0^2).
$$

为估计右端，将 $R_0=S+K$ 分解为对称部 $S=(R_0+R_0^T)/2$ 与反对称部 $K=(R_0-R_0^T)/2$。有 $\operatorname{tr}(SK)=0$，因为转置并循环求迹使这一迹等于其负值；$\operatorname{tr}(K^2)=-\|K\|_F^2$。因此

$$
\operatorname{tr}(R_0^2)=\|S\|_F^2-\|K\|_F^2\le\|S\|_F^2 .
$$

这个迹平方在本情形非负，是因为 $R_0$ 相似于对称矩阵；结论为

$$
\|P^{1/2}QP^{1/2}-tI\|_F\le \|\operatorname{sym}(PQ-tI)\|_F .
$$

其中 $\operatorname{sym}(M)=(M+M^T)/2$。这是从乘积的对称部分控制谱邻域的关键。对任意不知谱结构的矩阵，则不能把它的迹平方擅自解释为一个平方范数。

## 170.2 公共尺度内的一次完整校正

在 $C=\mathbb S_+^n$（$n\ge1$）上令 $F(X)=\mathcal A X+b$，$\mathcal A$ 是 Frobenius 空间上的 $m$-强单调线性算子且有 Lipschitz 常数 $L$、$0<m\le L$，固定 $\beta\in\mathbb S^n$。定义

$$
\mathcal N_\theta(t)=\{(X,Y):X,Y\succ0,\ Y=F(X)-\beta,\
               \|X^{1/2}YX^{1/2}-tI\|_F\le\theta t\}
$$

其中 $t>0,0<\theta<1$。由第166章中央路径存在性（取 $\tau=\sqrt t$），该集合非空。已知当前 $(X,Y)$ 在该邻域内，取下一目标 $t'=(1-\delta)t$（$0<\delta<1$），使用[第169章](169_psd_primal_dual_congruence_scaling.md)的共同尺度 $D$ 与冻结缩放方向。为缩短记号，写 $p=\widehat U,q=\widehat V$，则

$$
p+q=t'D^{-1}-D,\qquad
\langle p,q\rangle=\langle U,V\rangle=\langle U,\mathcal A U\rangle\ge0.
$$

由第169章的谱等式，$\|D^2-tI\|_F\le\theta t$，从而 $\lambda_{\min}(D)\ge\sqrt{(1-\theta)t}$；最大特征值不超过 $\sqrt{(1+\theta)t}$。所以

$$
\begin{aligned}
\|p\|_F^2+\|q\|_F^2
&\le\|p+q\|_F^2\\
&\le\frac{(\theta+\sqrt n\delta)^2t}{1-\theta}.
\end{aligned}
$$

第二行用 $p+q=D^{-1}(t'I-D^2)$，以及 $\|D^{-1}\|_2\le1/\sqrt{(1-\theta)t}$（$\|\cdot\|_2$ 是作用于 $\mathbb R^n$ 的算子范数）。若 $(\theta+\sqrt n\delta)/(1-\theta)<1$，则 $\|p\|_2,\|q\|_2<\lambda_{\min}(D)$，所以 $P=D+p,Q=D+q$ 严格正定。原更新 $X^+=R P R$、$Y^+=R^{-1}Q R^{-1}$ 也保持正定；且 $Y^+=F(X^+)-\beta$ 由仿射校正保持。

取乘积的对称部，

$$
\operatorname{sym}(PQ-t'I)=D^2-t'I+D\circ(p+q)+\operatorname{sym}(pq)
=\operatorname{sym}(pq)
$$

（这里 $\circ$ 是对称矩阵乘积）。因此第170.1节给出新谱残差的界

$$
\begin{aligned}
\|(X^+)^{1/2}Y^+(X^+)^{1/2}-t'I\|_F
&=\|P^{1/2}QP^{1/2}-t'I\|_F\\
&\le\|\operatorname{sym}(pq)\|_F\\
&\le\tfrac12(\|p\|_F^2+\|q\|_F^2).
\end{aligned}
$$

第一式因 $X^+Y^+=R P Q R^{-1}$ 与 $PQ$ 相似，两边对称正定代表同谱；最后用对称部是 Frobenius 正交投影（转置的对称与反对称部正交）以及 $\|pq\|_F\le\|p\|_F\|q\|_F$。关键在于不需要完整乘积 $PQ$ 自身的一阶非对称项消失。

## 170.3 半正定短步邻域的重复保持

**定理（矩阵短步法保持相对中央邻域）。** 取 $\theta=1/4,\delta=1/(8\sqrt n)$。若 $(X,Y)\in\mathcal N_{1/4}(t)$，则上一节的完整步给 $(X^+,Y^+)\in\mathcal N_{1/4}((1-\delta)t)$。从该邻域初始化后，达到原 VI 的 $\|X^k-X_*\|_F\le\varepsilon$ 的充分外层步数，可取

$$
\left\lceil 8\sqrt n\log\frac{(n+\sqrt n/4)t_0}{m\varepsilon^2}\right\rceil
$$

当对数参数大于1；否则取0。$\varepsilon,t_0>0$。

**证明。** 第一条的相对方向界是 $(3/8)/(3/4)=1/2<1$，所以保持正定。新谱残差不超过 $\frac12(3/8)^2t/(3/4)=3t/32$，而下一邻域半径 $t'/4$ 至少 $7t/32$。于是该完整步落在规定邻域。反复套用得 $t_k=t_0(1-\delta)^k$。对原解 $X_*,Y_*=F(X_*)-\beta$，因原解互补且 $X^k,Y^k$ 均正，强单调性给

$$
m\|X^k-X_*\|_F^2\le\langle X^k-X_*,Y^k-Y_*\rangle
\le\operatorname{tr}(X^kY^k).
$$

而 $\operatorname{tr}(X^kY^k)=\operatorname{tr}((X^k)^{1/2}Y^k(X^k)^{1/2})\le(n+\sqrt n/4)t_k$，因为谱残差的 Frobenius 范数至多 $t_k/4$，与 $I$ 的内积至多 $\sqrt n\,t_k/4$。用 $(1-\delta)^k\le e^{-\delta k}$ 即得步数保证。证毕。

这个结果只计外层线性化次数，要求全部冻结缩放方向在精确算术意义下求解；矩阵平方根与线性系统的实际成本仍要计入实现。它表明在仿射强单调场上，不必借助向量场的势函数，也能推出半正定短步的一个外层复杂度上界。

## 习题

<div data-mb-exercise="ch170-ex01">

取 $P=\begin{pmatrix}2&1\\1&1\end{pmatrix}$、$Q=\operatorname{diag}(1,2)$、$t=2$。计算第170.1节的对称部和反对称部平方范数，并用 $PQ$ 的特征值核对迹平方等式。说明这里谱残差与对称部范数是否相等。

</div>

<div data-mb-exercise="ch170-ex02">

设 $\mathcal A=I$、$b=\beta=0$，从 $X=Y=\sqrt t\, I$ 做一次短步。求两个方向及新谱残差范数。若缩尺度幅度 $\delta$ 固定而维数增长，为何中央邻域不一定保持？

</div>

<div data-mb-exercise="ch170-ex03">

令 $n=2,t=1,X=Y=D=\operatorname{diag}(1,17/16)$，在 $\mathbb S^2$ 上定义 $\mathcal A(H)=H+\begin{pmatrix}-2H_{12}&H_{11}\\H_{11}&0\end{pmatrix}$，$b=0$，取 $\beta=\mathcal A D-D$。证明其强单调常数可取1。取 $\delta=1/(8\sqrt2)$、$w=t'D^{-1}-D=\operatorname{diag}(w_1,w_2)$，解两个缩放方向 $p,q$ 的元素。说明 $D+p$ 与 $D+q$ 一般不交换，但仍可用第170.3节验收。

</div>

<div data-mb-exercise="ch170-ex04">

若 $n=9,m=1,t_0=1$，已有第170.3节的相对邻域初始化，目标 $\varepsilon=1/5$，计算正文指数公式给出的充分外层步数；若实际谱残差更小，是否需要坚持走满这个次数？

</div>

<div data-mb-exercise="ch170-ex05">

仍取 $\theta=1/4,\delta=1/(8\sqrt n)$，假设线性平衡方程精确保持，但公共尺度中的近似方向仅满足 $\|p+q-(t'D^{-1}-D)\|_F\le\sqrt t/32$。用正文估计证明完整步仍保持正定及下一相对邻域。可用 $\sqrt{5/4}\le5/4$ 与 $(3/8)/\sqrt{3/4}\le1/2$ 简化常数。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十章)
