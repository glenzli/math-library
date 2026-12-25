# 第一百六十六章 半正定投影的谱平滑与正定中央路径

对每个标量正部做平滑，不仅适用于正交象限，也可以在矩阵的谱上同时进行。但这里有一个新的问题：矩阵扰动通常不和参考矩阵交换，标量导数不能直接乘在矩阵元素上。利用平方根的 Sylvester 方程，可以算出光滑矩阵映射的整个导数，并发现它在 Frobenius 空间内仍保持原来那种内积结构。由此得到半正定问题的正定中央路径，且乘积误差依赖的是矩阵阶数，而不是对称矩阵空间的维数。

## 166.1 光滑矩阵正部及其导数

设 $n\ge1$，沿用 $\mathbb S^n$ 与 Frobenius 内积。给定 $\mu>0$，定义

$$
P_\mu(Z)=\tfrac12\left(Z+(Z^2+4\mu^2 I)^{1/2}\right),\qquad Z\in\mathbb S^n .
$$

根号内严格正定，按谱分解取正定平方根，且与 $Z$ 交换。令 $X=P_\mu(Z)$，则 $X,Z$ 在同一正交基下对角化；标量公式逐特征值应用，因此 $X$ 和 $X-Z$ 都正定，$X(X-Z)=\mu^2 I$。反过来，若 $X\succ0$、$X-Z\succ0$ 且这个矩阵乘积等于 $\mu^2 I$，则 $X-Z=\mu^2 X^{-1}$，所以 $X,Z$ 交换，逐特征值求唯一正根即得 $X=P_\mu(Z)$。

记硬投影为 $P_0=P_{\mathbb S_+^n}$。由第153章标量平滑误差，每个特征值上的差在 $[0,\mu]$，Frobenius 范数满足

$$
\|P_\mu(Z)-P_0(Z)\|_F\le\sqrt n\,\mu .
$$

为求导，令 $R=(Z^2+4\mu^2 I)^{1/2}\succ0$。同第163章的平方根差恒等式，扰动 $H$ 后平方根的增量 $\Delta$ 满足 $R\Delta+\Delta R=ZH+HZ+H^2-\Delta^2$。因为新旧平方根最低特征值均至少 $2\mu$，对方程 $R'\Delta+\Delta R=ZH+HZ+H^2$ 使用 Sylvester 逆界得 $\|\Delta\|_F=O(\|H\|_F)$，再代上一个恒等式得

$$
DP_\mu(Z)[H]=\tfrac12\bigl(H+\mathcal T_R^{-1}(ZH+HZ)\bigr),\qquad
\mathcal T_R(W)=RW+WR.
$$

余项为 $O(\|H\|_F^2)$，其中常数允许依赖于 $\mu,Z$。在 $Z$ 的正交特征基中，令 $\lambda_i$ 为特征值、$r_i=\sqrt{\lambda_i^2+4\mu^2}$，则导数逐元素系数为

$$
d_{ij}=\tfrac12\left(1+\frac{\lambda_i+\lambda_j}{r_i+r_j}\right).
$$

由于 $r_i>|\lambda_i|$，有 $0<d_{ij}<1$，并且 $d_{ij}=d_{ji}$。故 $DP_\mu(Z)$ 作为 Frobenius 内积下的线性算子是自伴的，谱严格在 $(0,1)$。这一导数处处连续：平方根差的同一 Sylvester 界给 $R$ 连续，而 $\mathcal T_R^{-1}$ 连续性由逆差恒等式 $\mathcal T_{R_1}^{-1}-\mathcal T_{R_2}^{-1}=\mathcal T_{R_1}^{-1}(\mathcal T_{R_2}-\mathcal T_{R_1})\mathcal T_{R_2}^{-1}$ 得到。

## 166.2 光滑映射仍保持关键的内积不等式

对 $Z,Z'$ 定义 $h=Z-Z'$。沿线段积分上节导数，得到 $P_\mu(Z)-P_\mu(Z')=\overline D h$，其中 $\overline D$ 是线段上导数的积分平均。对任意对称方向 $H$，积分加权保持自伴性与谱不等式，因此 $0\preceq\overline D\preceq I$，这里是 Frobenius 空间上的算子序。由谱定理

$$
\langle \overline D h,(I-\overline D)h\rangle
=\langle h,\overline D(I-\overline D)h\rangle\ge0.
$$

所以 $P_\mu$ 和 $I-P_\mu$ 都不扩张 Frobenius 距离。这恰是原闭凸投影用于强单调法映射的那条内积关系。不要求 $Z$ 和 $Z'$ 互相交换；不能只用两矩阵各自特征值间的标量差来代替这一证明。

## 166.3 正定中央路径怎样在非势场上建立

设 $F:\mathbb S^n\to\mathbb S^n$ 全局 $m$-强单调、$L$-Lipschitz，$0<m\le L$，右端为 $\beta\in\mathbb S^n$，给定 $a>0,\tau>0$ 并令 $\mu=\sqrt a\,\tau$。考虑平滑法映射 $\Phi_{\mu,a}(Z)=aF(P_\mu(Z))+Z-P_\mu(Z)$。方程 $\Phi_{\mu,a}(Z)=a\beta$ 等价于

$$
X\succ0,\quad Y\succ0,\quad Y=F(X)-\beta,\quad XY=\tau^2 I,\quad Z=X-aY.
$$

此时 $Y=(X-Z)/a$，以上一节的正根关系可互相验证。

**定理（正定中央解存在唯一，且统一逆界成立）。** 对任意给定的 $\mu,a>0$，平滑法映射是从 $\mathbb S^n$ 到自身的双射，且沿用第147章的 $q_a,K_a$，有

$$
\|Z-Z'\|_F\le K_a\|\Phi_{\mu,a}(Z)-\Phi_{\mu,a}(Z')\|_F.
$$

**证明。** 第166.2节给出对 $p=P_\mu(Z)-P_\mu(Z')$、$r=(Z-Z')-p$ 的内积 $\langle p,r\rangle\ge0$。令 $\Delta F=F(P_\mu(Z))-F(P_\mu(Z'))$、$w=a\Delta F+r$，则 $am\|p\|_F^2\le\langle p,w\rangle$，所以 $\|p\|_F\le\|w\|_F/(am)$。再用 $Z-Z'=w+p-a\Delta F$ 和强单调的平方估计 $\|p-a\Delta F\|_F\le q_a\|p\|_F$ 得到逆界与单射性。

为证明对任意 $a\beta$ 有原像，先取小尺度 $0<s<2m/L^2$、$\nu=\sqrt s\,\tau$。映射 $Z\mapsto P_\nu(Z)-s(F(P_\nu(Z))-\beta)$ 在整个完备空间 $\mathbb S^n$ 上为 $q_s$-收缩，相邻迭代差的几何级数估计给不动点。由矩阵正根关系，这给出 $X,Y\succ0$ 且 $XY=\tau^2I,Y=F(X)-\beta$。再取 $Z=X-aY$，按第166.1节的反向刻画 $P_\mu(Z)=X$，得到原尺度的方程根。证毕。

因此固定 $\tau$ 的中央解可以记为 $X_\tau,Y_\tau$；它与计算尺度 $a$ 无关，改变 $a$ 时平滑尺度应同步改变。原 VI 的唯一解 $X_*$ 及 $Y_*=F(X_*)-\beta$ 满足 $X_*,Y_*\succeq0$、$\langle X_*,Y_*\rangle=0$。后两个条件来自自对偶锥及 VI：测试 $0,2X_*$ 得正交，再测试任意半正定点得到 $Y_*$ 在对偶锥。反过来这三个条件也足以推出 VI。

## 166.4 中央路径的阶数取决于是否严格互补

展开强单调性内积，注意两个中央变量的乘积是 $\tau^2 I$，

$$
m\|X_\tau-X_*\|_F^2
\le\langle X_\tau-X_*,Y_\tau-Y_*\rangle
=n\tau^2-\operatorname{tr}(X_\tau Y_*)-\operatorname{tr}(X_*Y_\tau)
\le n\tau^2.
$$

最后两个迹非负由半正定自对偶性保证，因此 $\|X_\tau-X_*\|_F\le\sqrt{n/m}\,\tau$；系数是矩阵阶数 $n$，因为中央乘积的迹为 $n\tau^2$。也有 $\|Y_\tau-Y_*\|_F\le L\sqrt{n/m}\,\tau$。

若再假设严格互补 $X_*+Y_*\succ0$，则 $Z_*=X_*-aY_*$ 无零特征值。理由是 $\operatorname{tr}(X_*Y_*)=\|X_*^{1/2}Y_*^{1/2}\|_F^2=0$，所以 $X_*Y_*=0$，两者可在共同的正交基下对角化（对易的实对称矩阵可在各特征子空间内分别对角化）；正定的和保证每对特征值至少有一个严格正。记 $g=\min_i|\lambda_i(Z_*)|>0$。令 $Z_\tau=X_\tau-aY_\tau$，由前面距离估计，

$$
\|Z_\tau-Z_*\|_2\le (1+aL)\sqrt{n/m}\,\tau .
$$

充分小 $\tau$ 时，所有 $Z_\tau$ 的特征值绝对值至少 $g/2$（用单位向量范数的反三角不等式和对称性）。标量平滑误差的共轭有理化公式给

$$
\|X_\tau-P_0(Z_\tau)\|_F
=\|P_\mu(Z_\tau)-P_0(Z_\tau)\|_F\le2\sqrt n\,\mu^2/g.
$$

令 $X^+=P_0(Z_\tau)$。硬投影法映射残差满足 $\|\Phi_a(Z_\tau)-a\beta\|_F\le q_a\|X_\tau-X^+\|_F$，因为两者差是 $(I-aF)(X_\tau)-(I-aF)(X^+)$。第147章的原变量误差界给 $\|X^+-X_*\|_F\le q_a\|X_\tau-X^+\|_F/(am)$。相加并代 $\mu^2=a\tau^2$，得到严格互补条件下的二阶偏差

$$
\|X_\tau-X_*\|_F\le
\left(1+\frac{q_a}{am}\right)\frac{2a\sqrt n}{g}\tau^2 .
$$

退化零空间的存在可能使一阶偏差真实发生，正如向量象限模型；此处严格互补提供的是矩阵法映射根的谱隙，而不是固定坐标的逐元素互补条件。

## 习题

<div data-mb-exercise="ch166-ex01">

证明对任意对称 $Z$，两个矩阵 $X=P_\mu(Z)$ 和 $X-Z$ 都严格正定且矩阵乘积为 $\mu^2I$。对 $Z=\operatorname{diag}(0,-3)$、$\mu=2$ 计算这两个矩阵。

</div>

<div data-mb-exercise="ch166-ex02">

当 $Z=0$ 时，计算 $DP_\mu(Z)$。再取 $Z=\operatorname{diag}(2,-1)$、$\mu=1/2$，求该导数作用在纯非对角对称矩阵上的系数。令 $\mu\downarrow0$，核对它与硬投影导数的关系。

</div>

<div data-mb-exercise="ch166-ex03">

取 $F(X)=X$、$\beta=0$、$C=\mathbb S_+^n$。求中央解，并证明第166.4节的一阶偏差上界恰取等。说明这个例子的严格互补条件为何失效。

</div>

<div data-mb-exercise="ch166-ex04">

给定某中央解 $X=\operatorname{diag}(2,1)$、$Y=X^{-1}$、$\tau=1$（可取 $F(W)=W+Y-X,\ \beta=0$）。分别在 $a=1,4$ 的尺度中计算 $Z=X-aY$、$\mu=\sqrt a\,\tau$，并核对 $P_\mu(Z)=X$。

</div>

<div data-mb-exercise="ch166-ex05">

取 $F(X)=X-\operatorname{diag}(2,-1)$、$\beta=0$、$C=\mathbb S_+^2$。求原解和中央解，核对严格互补条件，并计算 $\lim_{\tau\downarrow0}\|X_\tau-X_*\|_F/\tau^2$。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十六章)
