# 习题解答

## 第一章　正负方向共存时，怎样选一个大的非负空间

<div data-mb-solution="sol-krein-01-01" data-mb-for="krein-01-01">

**1.1** 向量 $(a,b)$ 的形式平方为 $|a|^2-|b|^2$，故满足零等式的向量恰为 $|a|=|b|$ 的那些。若 $(u,v)$ 与每个 $(p,cp)$ 正交，就有 $(u-\bar c v)\bar p=0$ 对每个 $p$ 成立，即 $u=\bar c v$。正交补是 $\{(\bar c q,q):q\in\mathbb C\}$。在 $M$ 上，非零向量的形式平方与基本范数平方之比恰为 $(1-|c|^2)/(1+|c|^2)$，它正当且仅当 $|c|<1$。

</div>

<div data-mb-solution="sol-krein-01-02" data-mb-for="krein-01-02">

**1.2** 对任意 $p\in\ell^2$，有

$$
[(p,Cp),(p,Cp)]=\sum_{j\geq1}\left(1-\frac{j^2}{(j+1)^2}\right)|p_j|^2.
$$

每项权都正，因此 $p$ 非零时形式平方为正。算子 $C$ 为整个 $\ell^2$ 上的压缩，按定理 1.2 其图最大非负。取 $p=e_j$ 时，形式平方与基本范数平方之比趋于零，故它不一致正。这里 $C^*=C$。若 $(u,0)=(p,Cp)+(Cq,q)$，则 $q=-Cp$，所以 $(I-C^2)p=u$。逐坐标代入 $u_j=1/j$ 得

$$
p_j=\frac{(j+1)^2}{j(2j+1)}\longrightarrow\frac12 .
$$

这不属于 $\ell^2$，但 $u$ 属于 $\ell^2$，故和空间没有覆盖整个基本直和。

</div>

<div data-mb-solution="sol-krein-01-03" data-mb-for="krein-01-03">

**1.3** 方程为 $p+q/2=1$、$p/2+q=0$，解得 $p=4/3$、$q=-2/3$。于是两项依次为 $m=(4/3,2/3)$、$n=(-1/3,-2/3)$，其形式平方为 $[m,m]=4/3$、$[n,n]=-1/3$。直接相加为 $(1,0)$，并且 $[m,n]=-4/9+4/9=0$。

</div>

<div data-mb-solution="sol-krein-01-04" data-mb-for="krein-01-04">

**1.4** 负子空间的负坐标投影单射，因为核中的非零向量只能是 $(p,0)$，其形式平方 $\|p\|^2>0$，与负性矛盾。该空间线性嵌入 $H_-$，维数至多 $m$。子空间 $\{0\}\oplus H_-$ 的每个非零向量形式平方都是 $-\|q\|^2<0$，它达到上界，包括 $m=0$ 的零空间情形。

</div>

<div data-mb-solution="sol-krein-01-05" data-mb-for="krein-01-05">

**1.5** 写 $(u,v)=(p,Cp)+(C^*q,q)$。第二坐标给 $q=v-Cp$，代入第一坐标便得

$$
p=(I-C^*C)^{-1}(u-C^*v),\qquad P(u,v)=(p,Cp).
$$

因为 $\|C^*C\|=\|C\|^2<1$，算子几何级数给出有界逆，公式中的各个映射均有界，故 $P$ 有界。若 $x=m+n$ 和 $y=m'+n'$ 为图与其正交补的分解，则 $[Px,y]=[m,m']=[x,Py]$。

</div>

## 第二章　两个实特征值怎样碰到一起再离开实轴

<div data-mb-solution="sol-krein-02-01" data-mb-for="krein-02-01">

**2.1** 对角元素实且左下项 $i=-\bar i$，故 $A$ 为 $J$ 自伴。特征多项式 $\lambda^2-\lambda-1$ 的两根为 $\lambda_\pm=(1\pm\sqrt5)/2$。对每根取特征向量 $(1,(\lambda_\pm-2)/i)$。因为 $|\lambda_+-2|=(3-\sqrt5)/2<1$，而 $|\lambda_--2|=(3+\sqrt5)/2>1$，两条特征直线上非零向量的形式平方分别为正和负。乘以复数标量只使形式平方乘上其模平方。

</div>

<div data-mb-solution="sol-krein-02-02" data-mb-for="krein-02-02">

**2.2** 判别式为零意味着 $(a-d)^2=4|b|^2$，重根为 $\lambda=(a+d)/2$。若 $b\ne0$，矩阵 $A-\lambda I$ 非零且奇异，故秩为一、核为一维。对核中非零向量 $(p,q)$，其第一行给 $(a-d)p/2+bq=0$，所以 $p\ne0$ 且 $|q/p|=|a-d|/(2|b|)=1$，直线中性。若 $b=0$，判别式要求 $a=d$，此时 $A=aI$，任何一组基都可以作为特征基。

</div>

<div data-mb-solution="sol-krein-02-03" data-mb-for="krein-02-03">

**2.3** 由定理 2.2，$-i$ 在预解集也保证 $i$ 在预解集，因此 $A\pm iI$ 均有有界逆，$U$ 有界可逆。对有界可逆 $V$，对 $VV^{-1}=V^{-1}V=I$ 取伴随得 $(V^{-1})^\sharp=(V^\sharp)^{-1}$。于是

$$
U^\sharp=(A-iI)^{-1}(A+iI)=(A+iI)(A-iI)^{-1}=U^{-1} .
$$

中间换序成立，因为 $A+iI$ 与 $A-iI$ 可交换，也就与后者的逆可交换。因此 $[Ux,Uy]=[x,U^\sharp Uy]=[x,y]$。

</div>

<div data-mb-solution="sol-krein-02-04" data-mb-for="krein-02-04">

**2.4** $A$ 保持两个坐标子空间，故 $AJ=JA$。$J$ 自伴性写成 $A^*=JAJ$，与交换性合用即得 $A^*=A$。当 $\operatorname{Im} z\ne0$ 时，$\langle Ax,x\rangle$ 为实数，所以 Cauchy–Schwarz 给出

$$
\|(A-zI)x\|\|x\|\geq \big|\operatorname{Im}\langle (A-zI)x,x\rangle\big|
=|\operatorname{Im} z|\|x\|^2.
$$

该下界说明 $A-zI$ 单射、值域闭，后者是因为值域中的收敛列所对应的原像必为 Cauchy 列。其值域的 Hilbert 正交补为 $\ker(A-\bar z I)$，同一下界说明这个核为零。因此值域也稠密，必为全空间，且逆范数至多 $1/|\operatorname{Im} z|$。所有非实 $z$ 都在预解集中。

</div>

<div data-mb-solution="sol-krein-02-05" data-mb-for="krein-02-05">

**2.5** 由 $L^*=L$、$J^*=J$ 和 $J^2=I$，有 $(JL)^\sharp=J(LJ)J=JL$。有限维 Hilbert 谱定理给出正定可逆的平方根 $L^{1/2}$。计算

$$
L^{1/2} A L^{-1/2}=L^{1/2}J L^{1/2},
$$

右侧为 Hilbert 自伴，故有实特征值和特征基，相似性把这些性质带回 $A$。在例 2.3 中，$L_t=\begin{pmatrix}1&t\\t&1\end{pmatrix}$ 的特征值是 $1+t,1-t$，对应 $(1,1),(1,-1)$。因 $t\geq0$，它恰在 $0\leq t<1$ 时正定。

</div>
