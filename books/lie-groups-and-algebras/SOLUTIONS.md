# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1　解。** 按行乘列得到
$$
XY=\begin{pmatrix}4&2\\3&3\end{pmatrix},\qquad
YX=\begin{pmatrix}2&4\\1&5\end{pmatrix},\qquad
[X,Y]=\begin{pmatrix}2&-2\\2&-2\end{pmatrix}.
$$
若 $[X,Y]=sX+tY$，比较左下角得到 $t=2$，比较右上角得到 $2s=-2$，即 $s=-1$。但此时 $sX+tY$ 的左上角为 $s+2t=3$，与交换子的左上角 $2$ 不符。因此 $[X,Y]\notin\operatorname{span}_{\mathbb R}\{X,Y\}$。由定义 1.5，这个子空间不是子代数。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2　解。** 写 $x=\sum_{i=1}^3 x_i e_i$、$y=\sum_{j=1}^3 y_j e_j$。双线性延拓的公式为
$$
[x,y]=\sum_{i,j=1}^3 x_i y_j[e_i,e_j].
$$
基坐标唯一，所以这个公式确定了一个运算；固定一组坐标时，它对另一组坐标是线性的。由题设，所有基向量对都满足 $[e_j,e_i]=-[e_i,e_j]$，包括 $i=j$ 的情形。因此交换求和指标后，
$$
[y,x]=\sum_{i,j=1}^3 x_i y_j[e_j,e_i]=-[x,y].
$$
但是，对三元组 $(e_1,e_2,e_3)$，定义 1.3 中 Jacobi 恒等式左边的三项分别为
$$
\begin{aligned}
[e_1,[e_2,e_3]]&=[e_1,e_2]=e_1,\\
[e_2,[e_3,e_1]]&=[e_2,e_3]=e_2,\\
[e_3,[e_1,e_2]]&=[e_3,e_1]=e_3.
\end{aligned}
$$
它们的和是 $e_1+e_2+e_3\ne0$，所以这个双线性、反对称的运算不是李括号。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3　解。** 由定义 1.3 的双线性，$[T,0]=0$，并且对任意 $X,Y\in\mathfrak c_T$、$\alpha,\beta\in\mathbb K$，
$$
[T,\alpha X+\beta Y]=\alpha[T,X]+\beta[T,Y]=0.
$$
故 $\mathfrak c_T$ 是线性子空间。用定义 1.3 后的 Jacobi 改写式，
$$
[T,[X,Y]]=[[T,X],Y]+[X,[T,Y]]=0.
$$
这里两项各有一个零输入，故由双线性都为零。这说明 $[X,Y]\in\mathfrak c_T$，由定义 1.5 得到子代数结论。

在指定的矩阵情形，对任意 $X=\begin{pmatrix}a&b\\c&d\end{pmatrix}$，
$$
[P,X]
=\begin{pmatrix}c&d\\0&0\end{pmatrix}
-\begin{pmatrix}0&a\\0&c\end{pmatrix}
=\begin{pmatrix}c&d-a\\0&-c\end{pmatrix}.
$$
这恰在 $c=0$、$d=a$ 时为零。所以
$$
\mathfrak c_P
=\left\{\begin{pmatrix}a&b\\0&a\end{pmatrix}:a,b\in\mathbb R\right\}
=\operatorname{span}_{\mathbb R}\{I_2,P\}.
$$
虽然 $P\in\mathfrak c_P$，但取全矩阵空间中的 $Q$ 作另一个输入，例题 1.1 给出 $[Q,P]=-H$。它的两个对角项不同，不属于 $\mathfrak c_P$，故不满足定义 1.8 的理想条件。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4　解。** 任意一维子空间可写成 $L=\mathbb R X$，其中 $X\in\mathfrak b$ 非零。对 $s,t\in\mathbb R$，由定义 1.3 的双线性及 $[X,X]=0$，
$$
[sX,tX]=st[X,X]=0\in L.
$$
所以 $L$ 是子代数。

例题 1.9 已验证 $\mathbb R P$ 是 $\mathfrak b$ 的理想。由于单位矩阵与所有矩阵交换，$\mathbb R I_2$ 也满足定义 1.8。现在设 $L$ 是一个不同于 $\mathbb R P$ 的一维理想。两条不同的直线交集为 $\{0\}$：如果共享一个非零向量，两条直线就都由该向量张成。对任意 $Y\in\mathfrak b$，理想条件给出 $[Y,X]\in L$，例题 1.6 又给出 $[Y,X]\in\mathbb R P$，因此 $[Y,X]=0$。

写 $X=\begin{pmatrix}a&b\\0&d\end{pmatrix}$。分别取 $Y=H$ 和 $Y=P$，它们都在 $\mathfrak b$ 中。由例题 1.6 的公式，
$$
[H,X]=2bP,\qquad [P,X]=-(a-d)P.
$$
两式为零迫使 $b=0$ 且 $a=d$。于是 $X=aI_2$，并且 $a\ne0$，故 $L=\mathbb R I_2$。所求的一维理想恰为 $\mathbb R P$ 和 $\mathbb R I_2$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5　解。** 由 $\operatorname{tr}I_n=n$ 和命题 1.10 前的迹的线性公式，若 $X=X_0+\lambda I_n$ 且 $\operatorname{tr}X_0=0$，则 $\operatorname{tr}X=n\lambda$。由于 $n$ 在 $\mathbb K$ 中不为零，唯一可能的选择是
$$
\lambda=\frac{\operatorname{tr}X}{n},\qquad
X_0=X-\frac{\operatorname{tr}X}{n}I_n.
$$
这个 $X_0$ 的迹为 $\operatorname{tr}X-\frac{\operatorname{tr}X}{n}n=0$，所以这样的分解确实存在；公式也说明两部分都唯一。

单位矩阵与每个矩阵交换。用命题 1.4 中已验证的双线性展开，
$$
[X,Y]=[X_0,Y_0]+\mu[X_0,I_n]+\lambda[I_n,Y_0]
      +\lambda\mu[I_n,I_n]=[X_0,Y_0].
$$
当 $n=1$ 时，$\operatorname{tr}X$ 就是 $X$ 的唯一条目，因而 $\lambda I_1=X$，$X_0=0$；$Y$ 的分解也是如此。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1　解答。** 写 $Q=A(a,b)$，其中 $a^2+b^2=1$。由命题 2.4 的乘法公式，$J=A(0,1)$，且 $J^TQ=A(b,-a)$。所以 $Q\in U_{I_2}$ 的条件是 $a>0$，$Q\in U_J$ 的条件是 $b>0$。在重叠区域，两张图的坐标分别为 $u=b$ 和 $v=-a$。由 $a,b>0$ 和 $a^2+b^2=1$，
$$
\phi_{I_2}(U_{I_2}\cap U_J)=(0,1),\qquad
\phi_J(U_{I_2}\cap U_J)=(-1,0).
$$
从第一张图换到第二张图的公式是 $v=-\sqrt{1-u^2}$；逆公式是 $u=\sqrt{1-v^2}$。两个平方根的符号由 $v<0$ 和 $u>0$ 决定，不能任意选择。端点对应 $a=0$ 或 $b=0$，不在重叠区域内。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2　解答。** 按命题 2.6，取群内光滑曲线 $\alpha$，满足 $\alpha(0)=A$、$\alpha'(0)=X$。由于求逆光滑，$\beta(t)=\alpha(t)^{-1}$ 是经过 $A^{-1}$ 的光滑曲线。按定义 2.5，它的矩阵速度 $Z=\beta'(0)$ 就是 $\mathrm{d}\iota_A(X)$。

对 $\alpha(t)\beta(t)=I_n$ 使用命题 2.9，得
$$
0=XA^{-1}+AZ.
$$
左乘 $A^{-1}$，得到
$$
\mathrm{d}\iota_A(X)=-A^{-1}XA^{-1}.
$$
这个矩阵属于 $T_{A^{-1}}G$，因为它是曲线 $\beta$ 的速度。特别地，$\mathrm{d}\iota_{I_n}(X)=-X$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3　解答。** 在 $GL_1(\mathbb R)=\mathbb R\setminus\{0\}$ 中，负数各有一个与 $D$ 不交的负数邻域。若 $x>0$ 且 $x\notin D$，取 $k=\lfloor\log_2 x\rfloor$，则 $2^k<x<2^{k+1}$，开区间 $(2^k,2^{k+1})$ 不交于 $D$。所以 $D$ 在 $GL_1(\mathbb R)$ 中的补集是开集。但 $2^{-k}\to 0$（$k\to+\infty$），且 $0\notin D$，故 $D$ 在 $M_1(\mathbb R)=\mathbb R$ 中不闭。

乘法使指数相加，求逆使指数变号，所以 $D$ 是子群，单位元为 $2^0=1$。在每个 $2^k$ 处，环境开区间 $(2^{k-1},2^{k+1})$ 与 $D$ 的交只有 $\{2^k\}$。这个单点是定义 2.2 中以 $\mathbb R^0$ 为坐标域的图像。群运算在这些坐标中局部都是单点到单点的映射，故光滑。任何过 $1$ 的光滑曲线由于连续，在 $0$ 附近只能取值 $1$，所以 $T_1D=\{0\}$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4　解答。** $F(a,b)$ 的行列式为 $a>0$，且
$$
F(a,b)F(c,d)=F(ac,b+ad),\qquad
F(a,b)^{-1}=F(1/a,-b/a).
$$
乘积和逆矩阵的第一个参数均为正，且 $F(1,0)=I_2$，故 $H$ 是子群。矩阵的下方两项固定为 $0,1$，上方两项在开集 $(0,\infty)\times\mathbb R$ 中自由变化。这给出定义 2.2 的嵌入图像，投影到上方两项就是全局坐标。上述运算公式在该坐标中是光滑的。这个群确实不交换，例如 $F(2,0)F(1,1)=F(2,2)$，而 $F(1,1)F(2,0)=F(2,1)$。

按命题 2.6，在 $F(1,0)$ 处对参数化求导，得
$$
T_{I_2}H=\left\{\begin{pmatrix}u&v\\0&0\end{pmatrix}:u,v\in\mathbb R\right\}.
$$
具体地，每个这样的速度都由 $t\mapsto F(1+tu,tv)$ 在足够短的区间上实现。对坐标中的乘积 $(ac,b+ad)$ 使用乘积法则，所得曲线的起点为 $F(ac,b+ad)$，坐标速度为
$$
(uc+ar,\;v+ud+as).
$$
第一分量来自对 $ac$ 求导，第二分量来自 $b$ 的速度 $v$ 和 $ad$ 的速度 $ud+as$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5　解答。**

1. 对 $X\in V$，取过 $I_n$、速度为 $X$ 的群内曲线 $\gamma$。曲线 $A\gamma(t)$ 和 $\gamma(t)A$ 都经过 $A$，按命题 2.9，速度分别为 $AX$ 和 $XA$。所以 $AV$ 与 $VA$ 都包含在 $T_AG$ 中。反过来，若 $\eta$ 经过 $A$ 且速度为 $Z\in T_AG$，则 $A^{-1}\eta(t)$ 和 $\eta(t)A^{-1}$ 都经过 $I_n$，给出 $A^{-1}Z\in V$ 和 $ZA^{-1}\in V$。于是 $Z$ 同时属于 $AV$ 和 $VA$，两处等号成立。特别地，$Y\in V$ 时，$AY\in T_AG=VA$，故 $AYA^{-1}\in V$。
2. 取过 $I_n$、速度为 $X$ 的群内曲线 $\gamma$。由第 1 问，矩阵值曲线 $C(t)=\gamma(t)Y\gamma(t)^{-1}$ 的每个值都在 $V$ 中。这里用的是 $Y\in V$，不要求 $Y\in G$。由命题 2.6，$V$ 是有限维矩阵空间的线性子空间，因而闭：把 $V$ 的一组基延长为整个矩阵空间的一组基，$V$ 就由新增基向量对应的坐标全为零来刻画。因此差商 $(C(t)-C(0))/t$ 在 $t\ne 0$ 时属于 $V$，其极限 $C'(0)$ 也属于 $V$。练习 2.2 给出 $\gamma(t)^{-1}$ 在 $0$ 处的速度为 $-X$，于是逐项使用乘积法则可得
   $$
   C'(0)=XY+Y(-X)=XY-YX.
   $$
   这说明 $V$ 不仅是 $M_n(\mathbb R)$ 的实线性子空间，还对同阶矩阵的李括号封闭，满足前章矩阵李代数定义的两个条件。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 写成 $A=aI_2+N$，其中
$$
N=\begin{pmatrix}0&b\\0&0\end{pmatrix}.
$$
由于 $aI_2$ 与 $N$ 可交换，命题 3.9 给出 $e^{tA}=e^{taI_2}e^{tN}$。由定义 3.1，$e^{taI_2}=e^{ta}I_2$；又因 $N^2=0$，有 $e^{tN}=I_2+tN$。因此
$$
e^{tA}=e^{at}\begin{pmatrix}1&bt\\0&1\end{pmatrix}.
$$
对列向量初值应用命题 3.3，即取 $m=1$，得到唯一解
$$
x(t)=e^{at}\begin{pmatrix}u+btv\\v\end{pmatrix}.
$$
当 $a=0$ 时，指数因子为 $1$；当 $b=0$ 时，两个分量只是按同一因子 $e^{at}$ 缩放。公式不需要除以 $a$ 或 $b$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 先看群乘法。直接相乘得
$$
P(x,y,z)P(u,v,w)=P(x+u,y+v,z+w+xv).
$$
单位元是 $P(0,0,0)$，而 $P(x,y,z)$ 的逆是 $P(-x,-y,-z+xy)$，所以这些矩阵确实组成子群。

若 $\gamma(t)=P(x(t),y(t),z(t))$ 是所求曲线，则
$$
A=\gamma'(0)=\begin{pmatrix}0&a&c\\0&0&b\\0&0&0\end{pmatrix},
\qquad
A^2=\begin{pmatrix}0&0&ab\\0&0&0\\0&0&0\end{pmatrix},
\qquad A^3=0.
$$
由命题 3.6 和定义 3.1，$\gamma(t)=e^{tA}=I_3+tA+t^2A^2/2$。因此
$$
x(t)=at,\qquad y(t)=bt,\qquad z(t)=ct+\tfrac12 abt^2.
$$
反过来，对任意 $a,b,c\in\mathbb R$，这个指数矩阵始终具有 $P$ 的形式，故由命题 3.6 的反向结论，它确实给出 $G$ 中的单参数子群。于是 $z(t)$ 是线性函数当且仅当 $ab=0$。从乘法也能看出二次项为何出现：接续时 $z(s+t)$ 不只是 $z(s)+z(t)$，还要加上 $x(s)y(t)=abst$，正是二次项在接续时多出来的部分。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 令 $A=Q'(0)$。因为对所有 $t$ 有 $Q(t)^{\mathsf T}Q(t)=I_2$，且 $Q(0)=I_2$，在 $0$ 处用乘积法则求导可得
$$
A^{\mathsf T}+A=0.
$$
因此由例题 3.8，$A=\omega J$，其中 $\omega=A_{21}$。命题 3.6 给出 $Q(t)=e^{tA}=R(\omega t)$。若另一个角速度也给出同一条曲线，在 $0$ 处求导便会得到同一个 $A_{21}$，所以角速度唯一。

若 $\omega=0$，则每个 $t\in\mathbb R$ 都满足 $Q(t)=I_2$。若 $\omega\ne0$，则 $Q(t)=I_2$ 当且仅当 $\omega t\in 2\pi\mathbb Z$，故所求参数集合是
$$
\frac{2\pi}{|\omega|}\mathbb Z.
$$
由接续律，$T>0$ 是周期当且仅当 $Q(T)=I_2$：一个方向取 $t=0$ 即得，另一个方向用 $Q(t+T)=Q(t)Q(T)$。因此非恒定曲线的最小正周期是 $2\pi/|\omega|$；恒定曲线的每个正数都是周期，没有最小正周期。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 令 $F(t)=e^{tA}e^{tB}$，$H(t)=e^{t(A+B)}$。由命题 3.2，两者无穷次可微，且 $F(0)=H(0)=I_n$、$F'(0)=H'(0)=A+B$。对任意固定矩阵 $C$，同一命题给出 $(e^{tC})''=C^2e^{tC}$。对 $F$ 用两次乘积法则，混合项保持先 $A$ 后 $B$ 的乘法次序，于是
$$
F''(0)=A^2+2AB+B^2,\qquad
H''(0)=(A+B)^2=A^2+AB+BA+B^2.
$$
对 $F-H$ 的各元素使用二阶泰勒公式。由于它在 $0$ 处的值和一阶导数均为零，有
$$
F(t)-H(t)=\tfrac12 t^2(AB-BA)+o(t^2).
$$
除以 $t^2$ 并取极限，即得所求结果。

如果等式在 $0$ 的某个邻域内恒成立，那么这个极限为零，故 $AB=BA$。反过来，若 $AB=BA$，命题 3.9 给出等式对所有实 $t$ 成立。因此所求充要条件是 $[A,B]=0$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 固定 $t$。当 $t=0$ 时，两边都是 $I_n$。设 $t\ne0$，对充分大的正整数 $k$ 记
$$
P_k=\alpha(t/k),\qquad Q_k=e^{(t/k)A}.
$$
由 $\alpha$ 在 $0$ 处的可微性，以及命题 3.2 给出的指数在 $0$ 处的导数，两者都满足同一阶展开：
$$
P_k=I_n+\frac{t}{k}A+o(k^{-1}),\qquad
Q_k=I_n+\frac{t}{k}A+o(k^{-1}).
$$
用命题 3.2 证明中的行和范数衡量余项。因为 $t$ 固定，所以 $\|P_k-Q_k\|=o(k^{-1})$。又因为 $\|I_n\|=1$，存在不依赖于 $k$ 的常数 $C>0$，使充分大的 $k$ 都满足 $\|P_k\|,\|Q_k\|\le 1+C/k$。

逐个替换因子，可写成
$$
P_k^k-Q_k^k
=\sum_{j=0}^{k-1}P_k^{\,k-1-j}(P_k-Q_k)Q_k^j.
$$
展开右边第 $j$ 项得到 $P_k^{k-j}Q_k^j-P_k^{k-1-j}Q_k^{j+1}$，相邻项抵消，不需要 $P_k$ 与 $Q_k$ 可交换。由范数的乘法估计，
$$
\|P_k^k-Q_k^k\|
\le k(1+C/k)^{k-1}\|P_k-Q_k\|
\le ke^C\|P_k-Q_k\|\longrightarrow0.
$$
重复使用命题 3.4，得 $Q_k^k=e^{tA}$。这就证明了 $P_k^k\to e^{tA}$。

每个 $P_k^k$ 都在 $G$ 中，而极限 $e^{tA}$ 由命题 3.3 可逆。相对闭性于是给出 $e^{tA}\in G$。这对任意实 $t$ 都成立，所以命题 3.6 保证指数曲线是 $G$ 中初速度为 $A$ 的单参数子群，也保证任何具有同一初速度且在 $0$ 处可微的单参数子群都与它相同。

</div>

<div data-mb-solution="ch03-ex06-answer" data-mb-for="ch03-ex06">

**练习 3.6 题解。** 若 $A,C\in O(B)$，则 $(AC)^{\mathsf T}B(AC)=C^{\mathsf T}BC=B$。把 $A^{\mathsf T}BA=B$ 左、右乘 $(A^{-1})^{\mathsf T}$ 和 $A^{-1}$，得到 $(A^{-1})^{\mathsf T}BA^{-1}=B$，所以 $O(B)$ 是子群。映射 $A\mapsto A^{\mathsf T}BA$ 连续，相对闭性来自单点 $\{B\}$ 的闭性。

由定理 3.13，$X$ 属于切空间当且仅当 $e^{tX^{\mathsf T}}Be^{tX}=B$ 对每个实 $t$ 成立。对这个等式在零处求导得到 $X^{\mathsf T}B+BX=0$。反过来，若该矩阵为零，则对任意 $t$ 有
$$
\frac{d}{dt}\bigl(e^{tX^{\mathsf T}}B e^{tX}\bigr)
=e^{tX^{\mathsf T}}(X^{\mathsf T}B+BX)e^{tX}=0.
$$
取 $t=0$ 得到常值为 $B$，于是 $X$ 在切空间中。因 $B$ 对称且可逆，实线性映射 $X\mapsto BX$ 将该切空间同构到全体反对称实矩阵，中间的条件正是 $(BX)^{\mathsf T}+BX=0$。自由分量对应严格上三角的 $n(n-1)/2$ 个位置，这就是子群的实维数。

</div>

<div data-mb-solution="ch03-ex07-answer" data-mb-for="ch03-ex07">

**练习 3.7 题解。** 两个相对闭子群的交仍是相对闭子群，故定理 3.13 给出它的嵌入结构。同一定理说明，$X$ 属于交群的切空间，当且仅当 $\exp(tX)$ 对所有实 $t$ 同时属于两个群。这恰是 $X$ 同时属于 $T_IH_1$ 与 $T_IH_2$ 的条件。

令 $B=\operatorname{diag}(1,1,2)$。已知 $A^{\mathsf T} A=I_3$ 时，$A^{\mathsf T}BA=B$ 等价于 $BA=AB$。这样的 $A$ 保持 $B$ 的两个特征空间，即前两个坐标张成的平面与第三坐标轴。反过来，保持这两个空间的正交矩阵与 $B$ 交换，因为 $B$ 在每个空间上是标量。故交群为
$$
\{\operatorname{diag}(C,\epsilon): C\in O(I_2),\ \epsilon\in\{-1,1\}\}.
$$
由练习 3.6，切空间同时满足 $X^{\mathsf T}=-X$ 和 $X^{\mathsf T}B+BX=0$。代入第一式，第二式化为 $BX=XB$，所以 $X$ 按同样的特征空间分块。反对称性迫使最后一块为零，第一块是任意二阶反对称矩阵，故
$$
T_I(H_1\cap H_2)=
\left\{\begin{pmatrix}0&-a&0\\ a&0&0\\0&0&0\end{pmatrix}:a\in\mathbb R\right\}.
$$

</div>

<div data-mb-solution="ch03-ex08-answer" data-mb-for="ch03-ex08">

**练习 3.8 题解。** 对任意 $A,C\in\mathrm U(n)$，有 $(AC)^*AC=C^*A^*AC=I_n$，且 $A^{-1}=A^*$ 也属于 $\mathrm U(n)$。映射 $A\mapsto A^*A$ 连续，故 $\mathrm U(n)$ 相对闭。若 $X\in T_I\mathrm U(n)$，按定理 3.13，对所有实 $t$ 都有 $(e^{tX})^*e^{tX}=I_n$。在零处求导得到 $X^*+X=0$。反过来，这个条件给出 $(e^{tX})^*=e^{tX^*}=e^{-tX}$，由指数的逆元公式知 $(e^{tX})^*e^{tX}=I_n$，故 $X$ 属于切空间。

这样的 $X$ 有 $n$ 个纯虚对角元，每个贡献一个实参数。严格上三角的每个元素可任取复数，对应的下三角元素是其共轭的相反数。实维数因此为 $n+2\cdot n(n-1)/2=n^2$。当 $X$ 满足 $X^*=-X$ 时，$(\mathrm iX)^*=-\mathrm iX^*=\mathrm iX$。若 $\mathrm iX$ 也满足反厄米条件，则 $2\mathrm iX=0$。所以对非零 $X$ 而言，乘以 $\mathrm i$ 会离开切空间。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1。** 例题 4.7 说明 $\mathrm{GL}_2(\mathbb R)$ 的切空间是 $M_2(\mathbb R)$。由定义 4.2，
$$
\operatorname{Ad}_D(Y)
=\begin{pmatrix}a&0\\0&b\end{pmatrix}
 \begin{pmatrix}p&q\\r&s\end{pmatrix}
 \begin{pmatrix}a^{-1}&0\\0&b^{-1}\end{pmatrix}
=\begin{pmatrix}p&(a/b)q\\(b/a)r&s\end{pmatrix}.
$$
当 $a=b$ 时，所有矩阵都不动。当 $a\ne b$ 时，$a/b$ 和 $b/a$ 都不等于 $1$，因此不动的条件恰是 $q=r=0$，即 $Y$ 为对角矩阵。

代入 $a=e^t$、$b=e^{-t}$，两个非对角元变为 $e^{2t}q$ 和 $e^{-2t}r$，对角元不变。于是
$$
\left.\frac{d}{dt}\right|_{t=0}\operatorname{Ad}_{D(t)}(Y)
=\begin{pmatrix}0&2q\\-2r&0\end{pmatrix}.
$$
左乘 $H$ 把 $Y$ 的第二行变号，右乘 $H$ 把第二列变号，两者相减得到同一个矩阵。这也核对了命题 4.4，因为 $D(t)=\exp(tH)$，且 $H,Y\in M_2(\mathbb R)$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2。** 由定义 4.5 和 $N^2=0$，对任意 $Y\in M_2(\mathbb R)$ 有
$$
\operatorname{ad}_N^2(Y)
=N(NY-YN)-(NY-YN)N=-2NYN.
$$
再取一次与 $N$ 的交换子，得到 $-2(N^2YN-NYN^2)=0$，故 $\operatorname{ad}_N^3=0$。取 $Y=\begin{pmatrix}0&0\\1&0\end{pmatrix}$，则 $NYN=N$，所以 $\operatorname{ad}_N^2(Y)=-2N\ne0$。

由例题 4.7，$N\in T_I\mathrm{GL}_2(\mathbb R)$，故可用定理 4.6。其右边的算子级数在二次项后截断：
$$
\operatorname{Ad}_{\exp(tN)}(Y)
=Y+t(NY-YN)-t^2NYN.
$$
另一方面，$N^2=0$ 使矩阵指数分别化为 $\exp(tN)=I+tN$ 和 $\exp(-tN)=I-tN$。直接展开 $(I+tN)Y(I-tN)$，得到同一个多项式。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3。** 若第一条成立，则 $\operatorname{ad}_X(Y)=0$，所以 $\operatorname{ad}_X^k(Y)=0$ 对所有整数 $k\ge1$ 成立。由定理 4.6，$\operatorname{Ad}_{\exp(tX)}(Y)=\exp(t\operatorname{ad}_X)(Y)=Y$，得到第二条。反过来，第二条使这条曲线为常值，由命题 4.4，它在零点的导数 $[X,Y]$ 必为零。这两处都用到了 $X,Y\in T_I G$。

为比较第二、第三条，固定任意 $t$，记 $C=\exp(tX)$。由定义 4.2，$\operatorname{Ad}_C(Y)=Y$ 等价于 $CY=YC$。若 $CY=YC$，反复使用这个等式，$C$ 就与 $Y$ 的每个幂交换。于是 $C$ 与矩阵指数的收敛级数 $\exp(sY)$ 交换，对每个实数 $s$ 都成立。反过来，若 $C\exp(sY)=\exp(sY)C$ 对所有 $s$ 成立，可在 $s=0$ 处求导。上一章“矩阵指数与单参数子群”的零点导数公式给出 $\left.\frac{d}{ds}\right|_{s=0}\exp(sY)=Y$，从而 $CY=YC$。由于 $t$ 任意，第二条和第三条等价。

只要求在某个非零时刻不动是不够的。取例题 4.7 中的 $X=J$、$Y=H$，都属于 $T_I\mathrm{GL}_2(\mathbb R)$。在 $t=\pi$ 时，$\exp(\pi J)=-I$，共轭固定 $H$；但 $[J,H]=2S\ne0$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4。** 对任意 $Y\in M_n(\mathbb R)$，曲线 $I+tY$ 在零点附近可逆，因为行列式连续且在零点等于 $1$。由“矩阵李群与单位元处的切向量”一章的曲线刻画，$T_I\mathrm{GL}_n(\mathbb R)=M_n(\mathbb R)$。因此按定义 4.2，$g$ 在核中当且仅当它与每个 $n$ 阶实矩阵交换。

对于 $n\ge2$，先取 $Y=E_{ii}$。在 $gE_{ii}=E_{ii}g$ 中比较第 $(k,i)$ 项，其中 $k\ne i$：左边是 $g_{ki}$，右边是零。让 $i$ 取遍所有列，便知 $g$ 是对角矩阵。写成 $g=\operatorname{diag}(d_1,\ldots,d_n)$ 后，对任意 $i\ne j$ 有
$$
gE_{ij}=d_iE_{ij},\qquad E_{ij}g=d_jE_{ij}.
$$
两式相等要求 $d_i=d_j$，故 $g$ 是标量矩阵。反过来，每个非零标量矩阵都可逆，并与所有矩阵交换。$n=1$ 时，每个可逆矩阵本来就是非零标量矩阵，同一结论仍成立：
$$
\ker\operatorname{Ad}=\{\lambda I:\lambda\in\mathbb R,\ \lambda\ne0\}.
$$

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5。** 对 $g\in G$、$X\in\mathfrak g$ 和任意整数 $k\ge0$，都有 $gX^kg^{-1}=(gXg^{-1})^k$：当 $k=0$ 时两边都是 $I$，当 $k\ge1$ 时相邻的 $g^{-1}g$ 逐一抵消。共轭是矩阵空间上的连续线性映射，可以逐项作用于收敛的指数级数。因此由定义 4.2，
$$
g\exp(X)g^{-1}=\exp(gXg^{-1})=\exp(\operatorname{Ad}_g(X)).
$$

若 $g\in\ker\operatorname{Ad}$，这个公式说明 $g$ 与每个 $\exp(X)$ 交换，也就与这些指数的每个有限乘积交换。在题设的乘积假设下，这说明 $g\in Z(G)$。

反过来，若 $g\in Z(G)$，对任意 $X\in\mathfrak g$，4.2 节的单参数子群结论保证 $\exp(tX)\in G$ 对所有实数 $t$ 成立。所以 $g\exp(tX)g^{-1}=\exp(tX)$。在零点求导，得到 $gXg^{-1}=X$，故 $g\in\ker\operatorname{Ad}$。这一个方向不需要乘积假设。

最后取例题 4.8 的 $G=O(2)$。其中 $R_{\pi/2}=J$ 的共轭固定整个 $\mathfrak o(2)=\mathbb R J$，所以 $R_{\pi/2}\in\ker\operatorname{Ad}$。但反射 $F=\operatorname{diag}(1,-1)$ 满足 $FJF^{-1}=-J\ne J$，因此 $R_{\pi/2}\notin Z(G)$。这个群确实不满足乘积假设：$\mathfrak o(2)$ 中矩阵的指数都是行列式为 $1$ 的旋转，其有限乘积不可能等于行列式为 $-1$ 的 $F$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 的解答。** 单位元处的切空间以实数为速度坐标。对任意 $c\in\mathbb R$，乘法给出 $xc=cx$，所以由命题 5.2 和 5.8，左不变场和右不变场都是且仅是 $cx\partial_x$。题中的 $U$ 属于这类场，$V$ 不属于，因为它的系数 $x^2$ 不是 $x$ 的常数倍。两场在 $1$ 处的值都是 $\partial_x|_1$。

由命题 5.3 的坐标公式，
$$
[U,V]=(x\cdot 2x-x^2\cdot 1)\partial_x=x^2\partial_x.
$$
特别地，$[U,V]_1=\partial_x|_1\ne 0$，而两个单位元值作为一阶矩阵的交换子为零。任意光滑场的括号还取决于场在该点怎样变化，不能只用它们在该点的值来算。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 的解答。** 参数空间为 $\mathbb R^3$，在这套坐标中，$\partial_x,\partial_y,\partial_z$ 对应的速度矩阵分别是 $X,Y,Z$，所以 $T_IG$ 以 $X,Y,Z$ 为基。由命题 5.2，左不变场的速度矩阵分别是
$$
gX=X,\qquad gY=Y+xZ,\qquad gZ=Z.
$$
因此
$$
X^L=\partial_x,\qquad Y^L=\partial_y+x\partial_z,\qquad Z^L=\partial_z.
$$
由命题 5.3 的坐标公式，$[X^L,Y^L]=\partial_z=Z^L$，因为 $\partial_x x=1$。包含 $Z^L$ 的两个不同基场之间的括号都为零，因为所有系数与 $z$ 无关，而 $Z^L$ 的系数是常数。反序的括号取负，同一场与自身的括号为零，这两点都由定义 5.4 得到。矩阵方面，$XY=Z$ 而 $YX=0$，所以 $[X,Y]_{\mathrm{mat}}=Z$。

任意左不变场由单位元值 $A=pX+qY+rZ$ 决定。用 $Xg=X+yZ$、$Yg=Y$ 和 $Zg=Z$，得到
$$
gA=A+qxZ,\qquad Ag=A+pyZ.
$$
由命题 5.9，该场同时右不变，当且仅当对所有 $x,y$ 都有 $qx=py$。分别令 $y=0$ 和 $x=0$，得到 $q=p=0$；反过来这两个系数为零就满足条件。所求场恰为 $r\partial_z$，其中 $r\in\mathbb R$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 的解答。** 先说明对每个 $A\in T_IG$，$e^{tA}$ 对所有实 $t$ 属于 $G$。命题 5.2 给出光滑场 $A^L$。在 $I$ 的一张实坐标图中，它是欧氏开集上的光滑向量场；用《动力系统与遍历理论》第四章 §4.1引用的有限维局部存在定理，得到从 $I$ 出发的局部积分曲线 $b(t)\in G$。若群为零维，则 $A=0$，直接成立。否则，嵌入到矩阵空间后 $b'=bA$，故 $\bigl(b(t)e^{-tA}\bigr)'=0$，从而对充分小的 $|t|$ 有 $b(t)=e^{tA}$。这里指数的收敛、求导与同一矩阵的加法公式来自第三章命题 3.2、3.4；复矩阵用同样的绝对收敛级数与乘法。任给 $t\in\mathbb R$，选正整数 $m$ 使 $t/m$ 落在上述局部区间，则 $e^{tA}=(e^{(t/m)A})^m\in G$。这样不需要借用第三章对相对闭子群的论证。

由命题 5.2 和 5.8，两条曲线的方程为 $c'=cX$ 和 $d'=Yd$。由刚证明的结论，
$$
c(t)=ge^{tX},\qquad d(t)=e^{tY}g
$$
对所有 $t\in\mathbb R$ 都在 $G$ 中。由矩阵指数求导公式，$c'=cX$、$d'=Yd$，且两条曲线都从 $g$ 出发。

若 $\widetilde c$ 是含 $0$ 的区间上的另一条解，则
$$
\frac{d}{dt}\bigl(\widetilde c(t)e^{-tX}\bigr)
=\widetilde c(t)Xe^{-tX}-\widetilde c(t)Xe^{-tX}=0.
$$
所以 $\widetilde c(t)e^{-tX}$ 恒等于它在 $0$ 处的值 $g$。同样，若 $\widetilde d'=Y\widetilde d$，则 $e^{-tY}\widetilde d(t)$ 的导数为零，因为 $Y$ 与 $e^{-tY}$ 交换。故两条积分曲线各自唯一。

记 $\Phi_t(g)=ge^{tX}$、$\Psi_s(g)=e^{sY}g$。对任意实数 $s,t$，由乘法结合律，
$$
(\Phi_t\circ\Psi_s)(g)=e^{sY}ge^{tX}=(\Psi_s\circ\Phi_t)(g).
$$
注意，左不变场 $X^L$ 的时间映射是右平移，而右不变场 $Y^R$ 的时间映射是左平移。直接计算括号也能看到同样的相容性：$(dY^R)_g[X^L_g]=Y(gX)$，而 $(dX^L)_g[Y^R_g]=(Yg)X$。两项相等，由命题 5.3，$[X^L,Y^R]=0$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 的解答。** 反演是光滑的，且是自己的逆。对 $W\in T_hG$，取一条经过 $h$、速度为 $W$ 的群内曲线 $\gamma$。把 $\gamma(t)\gamma(t)^{-1}=I$ 在 $0$ 处求导，得到
$$
Wh^{-1}+h(d\iota)_h[W]=0,\qquad
(d\iota)_h[W]=-h^{-1}Wh^{-1}.
$$
这也表明反演送出的场是光滑的。用命题 5.2 中的 $X^L_h=hX$ 代入上述微分，得到 $-Xh^{-1}$。由命题 5.8，这正是 $-X^R$ 在 $\iota(h)$ 处的值。

对任意局部光滑实值函数 $f$，链式法则给出
$$
\bigl((\iota_*U)f\bigr)\circ\iota=U(f\circ\iota).
$$
分别对两个求导次序应用此式，由定义 5.4 得
$$
\begin{aligned}
\bigl([\iota_*U,\iota_*V]f\bigr)\circ\iota
&=U\bigl(V(f\circ\iota)\bigr)-V\bigl(U(f\circ\iota)\bigr)\\
&=[U,V](f\circ\iota)\\
&=\bigl((\iota_*[U,V])f\bigr)\circ\iota.
\end{aligned}
$$
反演是满射，故两个场对所有局部函数作用相同。由命题 5.3 的唯一性，它们是同一个场。

最后，按定义 5.4，两个场同时取负不改变它们的括号。因此对 $X,Y\in T_IG$，由上式和命题 5.5，
$$
[X^R,Y^R]
=[-X^R,-Y^R]
=\iota_*[X^L,Y^L]
=\iota_*\bigl([X,Y]_{\mathrm{mat}}\bigr)^L
=-\bigl([X,Y]_{\mathrm{mat}}\bigr)^R.
$$

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 的解答。** 固定 $X\in\mathfrak g$，记 $F(g)=gXg^{-1}$。由命题 5.9，$X^L=X^R$ 等价于 $F(g)=X$ 对所有 $g\in G$ 成立。由命题 5.2，每个 $g$ 处的速度都可写成 $gY$，其中 $Y\in\mathfrak g$。用练习 5.4 中的求逆微分和乘积法则，得到
$$
\begin{aligned}
(dF)_g[gY]
&=gYXg^{-1}-gXg^{-1}(gY)g^{-1}\\
&=g(YX-XY)g^{-1}.
\end{aligned}
$$
若 $F$ 恒等于 $X$，在 $I$ 处用此式就得到 $YX-XY=0$ 对所有 $Y\in\mathfrak g$ 成立。这一方向不需要连通性。

反过来，若 $X$ 和每个 $Y\in\mathfrak g$ 都交换，上式说明 $(dF)_g$ 在每一点都是零映射。在任一点附近取坐标像为小开球的坐标域，沿坐标球内的直线段考察 $F$，其每个实坐标分量的导数都为零。因此 $F$ 在这样的邻域内是常量。集合 $\{g\in G:F(g)=X\}$ 含有 $I$，并且它与它的补集都开。**这一步之后才用到连通性**：该集合必须是整个 $G$，于是 $X^L=X^R$。不连通时，只能推出 $F$ 在每个连通分支内恒定，不同分支上的值可能不同。例 5.10 中，取 $X=J$ 就有 $F(I)=J$ 而 $F(S)=-J$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 的解答。** $\mathrm{GL}_n^+(\mathbb R)$ 是行列式为正的开子群，故单位元切空间是 $M_n(\mathbb R)$；目标 $\mathbb R_{>0}$ 的单位元切空间是 $\mathbb R$。行列式展开中，一次项只能从主对角线的某一项取 $tX_{ii}$，其他项取单位矩阵的项，所以
$$
\det(I+tX)=1+t\operatorname{tr}X+O(t^2),\qquad D\det(X)=\operatorname{tr}X.
$$
群核是 $\mathrm{SL}_n(\mathbb R)$，它的李代数由命题 6.5 得为所有迹零矩阵。目标的一参数子群 $e^{tc}$ 的初速度是 $c$；由定理 6.1，
$$
\det(e^{tX})=e^{t\operatorname{tr}X}.
$$
取 $t=1$ 即得结论。微分满射，因为 $\operatorname{tr}E_{11}=1$。当 $n\ge2$ 时，它不单射，不能套用定理 6.8；这时核也不是离散的，例如非恒定路径 $I+tE_{12}$ 全在核内。$n=1$ 时原映射就是 $\mathbb R_{>0}$ 的恒等映射，确为一层覆盖。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 的解答。** 每个 $(z,w)$ 都是 $(z,1)(1,w)$，故同态由两个因子上的限制唯一决定。对每个因子应用例题 6.4，得到两个整数 $a,b$，且 $\phi(z,w)=z^aw^b$。反过来，每对整数都给出光滑同态，而在各因子上的微分分别可读出 $a,b$，所以二者唯一。

当 $(a,b)\ne(0,0)$，写 $g=\gcd(|a|,|b|)>0$，$a=ga',b=gb'$。取整数 $u,v$ 使 $a'u+b'v=1$。换坐标
$$
(Z,W)=\bigl(z^{a'}w^{b'},z^{-v}w^u\bigr)
$$
的整数指数矩阵行列式为 $a'u+b'v=1$，故它的逆矩阵仍为整数矩阵，给出环面上的光滑逆。新坐标下同态就是 $(Z,W)\mapsto Z^g$，所以核由 $g$ 个圆 $\{Z=\zeta\}\times S^1$ 构成，其中 $\zeta$ 遍历 $g$ 次单位根。这些圆不相交，每个都连通，在核内又开又闭，恰是全部连通分支。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 的解答。** 直接相乘得 $S R(\theta) S^{-1}=R(-\theta)$。对任一 $\phi:\mathrm O(2)\to S^1$，目标交换，从而 $\phi(R(\theta))=\phi(R(-\theta))=\phi(R(\theta))^{-1}$。因此旋转子群的像只可能在 $\{1,-1\}$。旋转子群连通，且包含单位元，所以它的像恒为 $1$。又因 $S^2=I$，有 $\phi(S)\in\{1,-1\}$。每个行列式为负的正交矩阵都可写为 $SR(\theta)$，故这个符号决定整个同态；两种取值得到常值 $1$ 与行列式，均为光滑映射。

$\mathrm O(2)$ 的单位元分支正是 $\mathrm{SO}(2)$：后者是连通的旋转圆，行列式的符号在任一连通分支内恒定。因此这两个同态在单位元分支上一致，微分均为零；推论 6.3 本来也只在该分支内从微分推出唯一性。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 的解答。** 用 $J$ 作为每个旋转因子的单位切空间基，则微分为
$$
D\Phi(s,t)=(2s+t,\,3t),\qquad
[D\Phi]=\begin{pmatrix}2&1\\0&3\end{pmatrix}.
$$
核由 $2s+t=2\pi m,\ 3t=2\pi n$（$m,n\in\mathbb Z$）给出，故
$$
(s,t)=m(\pi,0)+n(-\pi/3,\,2\pi/3).
$$
这两向量线性无关，且所有核元素恰是它们的整数线性组合。因目标是连通环面且 $D\Phi$ 可逆，定理 6.8 说明它是覆盖。

改为环面作为源，角度写成 $(z,w)=(e^{\mathrm i s},e^{\mathrm i t})$，诱导同态为 $(z,w)\mapsto(z^2w,w^3)$。它具有同一微分矩阵。核中 $w$ 可为三个三次单位根之一，每个 $w$ 唯一决定方程 $z^2=w^{-1}$，而该方程在圆上有两个解。因此诱导覆盖恰有六层。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 的解答。** 将 $(\mathbb R,+)$ 视为实上三角幺幂二阶矩阵的子群，即 $t\mapsto I+tE_{12}$。它的李括号为零。若 $f$ 是所求同态，定理 6.1 给出
$$
Df(E_{12})=Df([E_{11},E_{12}])=[Df(E_{11}),Df(E_{12})]=0.
$$
记 $Df(E_{11})=c$，这两个基向量上的值完全决定微分。函数 $f_c(g(a,b))=c\log a$ 是光滑同态：第一坐标在群乘法中相乘；在单位元处，它对 $E_{11}$ 的微分为 $c$、对 $E_{12}$ 的为零。由于 $(a,b)\in(0,\infty)\times\mathbb R$ 给出连通的坐标域，推论 6.3 说明 $f=f_c$。任意 $c\in\mathbb R$ 都可，且参数唯一。

</div>

<div data-mb-solution="ch06-ex06-answer" data-mb-for="ch06-ex06">

**练习 6.6 的解答。** 从加法群 $\mathbb R^2$ 到乘法与加法的积群 $S^1\times\mathbb R$，映射 $f(x,y)=(e^{2\pi\mathrm i x},y)$ 是满射李群同态。其核为 $H$，所以定理 6.12 将 $G/H$ 与 $S^1\times\mathbb R$ 识别。对 $z\in S^1\setminus\{-1\}$，令
$$
t(z)=\frac1\pi\arctan\!\left(\frac{\operatorname{Im} z}{1+\operatorname{Re} z}\right).
$$
分母为正，且半角公式给出 $t(z)\in(-1/2,1/2)$ 和 $e^{2\pi\mathrm i t(z)}=z$。故 $s(z,y)=(t(z),y)$ 是单位陪集附近的一个光滑截面。$H$ 离散，$T_0H=\{0\}$。识别目标切空间为 $\mathrm i\mathbb R\times\mathbb R$ 后，商投影的微分为 $(u,v)\mapsto(2\pi\mathrm i u,v)$，是线性同构。

</div>

<div data-mb-solution="ch06-ex07-answer" data-mb-for="ch06-ex07">

**练习 6.7 的解答。** $G$ 在 $\mathbb R^n\setminus\{0\}$ 上按矩阵乘法作用。任何非零向量 $v$ 都能补成一组基，从而作某个可逆矩阵的第一列，故作用传递。$e_1$ 的稳定子正是 $H$。由定理 6.11，$gH\mapsto ge_1$ 将商识别为 $\mathbb R^n\setminus\{0\}$。在 $v_1\ne0$ 的开集上，取 $s(v)=(v\ \ e_2\ \cdots\ e_n)$。其行列式是 $v_1$，所以 $s(v)\in G$，且 $s(v)e_1=v$。

$H$ 是仿射子空间 $\{A\in M_n(\mathbb R):Ae_1=e_1\}$ 与可逆开集的交，故 $T_IH=\{X:Xe_1=0\}$。第一列的 $n$ 个分量全被固定，其余 $n^2-n$ 个分量可以自由变化，所以 $\dim H=n^2-n$。当 $n\ge2$，取 $h=\operatorname{diag}(1,2,1,\ldots,1)\in H$，令 $g$ 交换 $e_1,e_2$ 并固定其他标准基向量，则 $g^{-1}hg\,e_1=2e_1$，故 $g^{-1}hg\notin H$。当 $n=1$ 时，$H$ 是单位子群，截面公式给出单列矩阵 $(v)$。

</div>

<div data-mb-solution="ch06-ex08-answer" data-mb-for="ch06-ex08">

**练习 6.8 的解答。** 正交矩阵 $A$ 有 $(\det A)^2=1$，所以 $\det:O(n)\to\{1,-1\}$ 是到离散乘法群的同态。它在每点附近为常值，故光滑。反射矩阵 $R=\operatorname{diag}(-1,1,\ldots,1)$ 的行列式为 $-1$，故同态满射。其核为 $\mathrm{SO}(n)$，因此商李群就是 $\{1,-1\}$。为 $1$ 取代表 $I_n$，为 $-1$ 取代表 $R$，给出全局截面，因定义域离散而光滑。$\mathrm{SO}(n)$ 是 $O(n)$ 中含 $I_n$ 的开子集，故两者在该点有同一个切空间。$n=1$ 时两切空间都是零空间，上述代表仍成立。

</div>

<div data-mb-solution="ch06-ex09-answer" data-mb-for="ch06-ex09">

**练习 6.9 的解答。** 记 $p_{12}:G_1\times G_2\to (G_1\times G_2)/(H_1\times H_2)$ 和 $p_i:G_i\to G_i/H_i$ 为投影。两个元素在同一 $H_1\times H_2$ 陪集内，恰好是各自的两个分量分别在同一 $H_i$ 陪集内。故题设映射 $T$ 良定义且双射。由 $T\circ p_{12}=p_1\times p_2$，定理 6.10 的判据给出 $T$ 光滑。若 $s_i$ 是 $p_i$ 在开集 $U_i$ 上的截面，则 $T^{-1}$ 在 $U_1\times U_2$ 上写成 $(x_1,x_2)\mapsto p_{12}(s_1(x_1),s_2(x_2))$，因而光滑。若两个 $H_i$ 正规，乘积子群也正规，且 $T$ 在两侧将分量代表元的乘积送到分量陪集的乘积，故它保持群运算。

</div>

<div data-mb-solution="ch06-ex10-answer" data-mb-for="ch06-ex10">

**练习 6.10 的解答。** 分别记 $p_H:G\to G/H$、$p_K:G\to G/K$。因为 $H\subseteq K$，同一 $H$ 陪集的元素也在同一 $K$ 陪集内。故 $F$ 良定义，由 $p_K$ 满射得 $F$ 满射。等式 $F\circ p_H=p_K$ 与截面判据给出 $F$ 光滑。微分满足
$$
(dF)_{gH}\circ(dp_H)_g=(dp_K)_g.
$$
右边满射，所以 $(dF)_{gH}$ 满射。按常秩坐标，$C=F^{-1}(eK)$ 是 $G/H$ 的嵌入子流形。

因为 $gK=eK$ 等价于 $g\in K$，$C$ 的元素恰是由 $K$ 中元素表示的 $H$ 陪集。故题设映射 $\iota:K/H\to C$ 双射。$p_H|_K$ 取值于 $C$，在 $C$ 的嵌入坐标里投影到自由分量即看出它作为到 $C$ 的映射是光滑的。于是 $\iota$ 由 $K\to K/H$ 的截面判据知为光滑。反过来，若 $s:U\to G$ 是 $p_H$ 的局部截面，则对 $x\in C\cap U$，有 $p_K(s(x))=F(x)=eK$，所以 $s(x)\in K$。$K$ 是 $G$ 的嵌入子流形，故 $s|_{C\cap U}$ 是到 $K$ 的光滑映射。将它与投影 $K\to K/H$ 复合得到 $\iota^{-1}|_{C\cap U}$，所以逆也光滑。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 的解答。** 令 $K_u(v)=u\times v$。用定理 7.4，三个微分矩阵依次是
$$
2K_{\mathbf i}=2\begin{pmatrix}0&0&0\\0&0&-1\\0&1&0\end{pmatrix},\quad
2K_{\mathbf j}=2\begin{pmatrix}0&0&1\\0&0&0\\-1&0&0\end{pmatrix},\quad
2K_{\mathbf k}=2\begin{pmatrix}0&-1&0\\1&0&0\\0&0&0\end{pmatrix}.
$$
第一个不带系数 $2$ 的矩阵乘第二个不带该系数的矩阵，得到 $E_{21}$；换序得到 $E_{12}$。因此前两个微分矩阵的交换子等于 $4(E_{21}-E_{12})=4K_{\mathbf k}$。另一方面，四元数乘法给出 $[\mathbf i,\mathbf j]=2\mathbf k$，取微分也是 $4K_{\mathbf k}$，两边一致。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 的解答。** 这里 $a=1/2$，$u=(\mathbf i+\mathbf j+\mathbf k)/2$，所以单位轴 $n=(\mathbf i+\mathbf j+\mathbf k)/\sqrt3$，半角为 $\pi/3$，转角为 $2\pi/3$。将 $v=\mathbf i$ 代入命题 7.2 的公式，三项依次为
$$
-\tfrac12\mathbf i,\qquad
\tfrac12(\mathbf i+\mathbf j+\mathbf k),\qquad
\tfrac12(\mathbf j-\mathbf k).
$$
和为 $\mathbf j$。循环保留这组基的叉积关系，代入 $\mathbf j,\mathbf k$ 分别得到 $\mathbf k,\mathbf i$。因此 $\rho(q)$ 的阶为三。

在由 $1,n$ 张成的实二维子代数中，$n^2=-1$，所以角加法公式给出 $q^3=\cos\pi+n\sin\pi=-1$、$q^6=1$。因为像的阶为三，$q$ 的阶必为三的倍数；又 $q^3\ne1$，故 $q$ 的阶为六。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 的解答。** 该旋转固定 $\mathbf i$，并将垂直平面转过 $\pi$。由命题 7.2，取 $q=\cos(\pi/2)+\mathbf i\sin(\pi/2)=\mathbf i$ 即得到它；由定理 7.4，另一个且唯一另一个原像是 $-\mathbf i$。两者写成
$$
\begin{pmatrix}\mathrm i&0\\0&-\mathrm i\end{pmatrix},\qquad
\begin{pmatrix}-\mathrm i&0\\0&\mathrm i\end{pmatrix}.
$$
各自的平方都是 $-I_2$，而不是 $I_2$。但 $-I_2$ 对应 $-1$，在 $\rho$ 的核内，所以旋转的平方为 $I_3$。这正是核让群元素的阶在取像时下降的一个例子。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 的解答。** 记 $c=\cos(\pi t),s=\sin(\pi t)$。两条回路各自从 $1$ 出发的提升为 $c+s\mathbf i$、$c+s\mathbf j$。由于 $\rho$ 是同态，按原次序把两条提升逐点相乘，
$$
(c+s\mathbf i)(c+s\mathbf j)
=c^2+cs(\mathbf i+\mathbf j)+s^2\mathbf k
$$
就得到 $A(t)B(t)$ 的提升。起点与终点都是 $1$，由引理 7.5 这是给定起点的唯一提升。终点为 $1$，故按推论 7.7，底面的乘积回路可缩；也可先把 $S^3$ 上的提升按引理 7.6 缩成常值，再投影回去。单独的两条回路却都提升到 $-1$，不可缩。这个检验用的是群乘法，不是对不同旋转轴的角度作加法。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 的解答。** 记 $q=a+u$，令 $K_u(v)=u\times v$。由命题 7.2，
$$
R=(a^2-|u|^2)I+2uu^{\mathsf T}+2aK_u.
$$
因此 $\operatorname{tr}R=3a^2-|u|^2=4a^2-1$，且 $R-R^{\mathsf T}=4aK_u$。若 $\operatorname{tr}R>-1$，定理 7.4 的两个原像实部互为相反数且不为零，恰有一个实部为正。由上式读出
$$
a=\tfrac12\sqrt{1+\operatorname{tr}R},
\qquad
u=\frac1{4a}(R_{32}-R_{23},\,R_{13}-R_{31},\,R_{21}-R_{12}).
$$
这给出该开集上的连续选取，尤其在单位元附近有效。

若存在全局连续选取 $s$，使 $\rho(s(R))=R$，乘一个固定符号后可令 $s(I)=1$。将例题 7.3 的旋转回路代入 $s$，得到一条从 $1$ 出发、又回到 $1$ 的提升；然而该回路的唯一提升终点是 $-1$。这和引理 7.5 矛盾，所以全局连续选取不存在。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 取 $H=\begin{pmatrix}1&0\\0&0\end{pmatrix}$、$N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$，以及 $g=\begin{pmatrix}a&b\\0&1\end{pmatrix}$。矩阵乘法给 $gHg^{-1}=H-bN$、$gNg^{-1}=aN$；故伴随矩阵在这组基下为 $\begin{pmatrix}1&0\\-b&a\end{pmatrix}$，$J(g)=a$。从 $(a,b)\exp(tH)=(ae^t,b)$ 得 $H^{\mathrm L}=a\partial_a$。左密度系数为 $a^{-2}$，于是其散度为
$$
a^2\partial_a(a^{-2}a)=-1.
$$
而 $[H,N]=N$、$[H,H]=0$，所以 $\operatorname{tr}(\operatorname{ad}_H)=1$，与推论 8.4 一致。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 固定左因子时，平移对输入坐标的线性部分是单位矩阵加上 $(3,2)$ 位的 $x$；固定右因子时是单位矩阵加上 $(3,1)$ 位的 $b$。两者行列式都为 $1$，故 $|dx\,dy\,dz|$ 双侧不变。将单位元的三个坐标方向左移，得到 $X=\partial_x,\ Y=\partial_y+x\partial_z,\ Z=\partial_z$。唯一基本非零括号为 $[X,Y]=Z$（及反序的负号），而 $Z$ 与全部基向量交换。故任一 $\operatorname{ad}$ 都把全李代数送到中央的 $Z$ 方向，并杀死 $Z$；这些算子的迹全为零，与 $J=1$ 相符。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 左乘固定 $B$ 是对 $n$ 个列向量各作同一个线性变换 $B$，故雅可比绝对值是 $|\det B|^n$。而密度系数在 $BA$ 处为 $|\det B|^{-n}|\det A|^{-n}$，正好抵消。右乘 $B$ 可将每一行作行向量变换来读，雅可比绝对值仍是 $|\det B|^n$，同样抵消。计算对任意可逆 $A,B$ 成立，不要求行列式为正。绝对值已经正确处理方向翻转，也使可把一个分支搬到另一分支的平移保持同一份密度。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 在第 $m$ 条直线上，左乘 $(n,x)$ 将输入 $y$ 改为 $x+2^ny$，并送到第 $n+m$ 条直线。该分支取 $2^{-(n+m)}|dy_{\rm new}|$，拉回为 $2^{-m}|dy|$，故左密度在第 $m$ 分支是 $2^{-m}|dy|$。右乘固定 $(m,y)$ 时，在第 $n$ 条线只对连续坐标作平移（导数为 $1$），所以各分支统一取 Lebesgue 密度便右不变。两份在单位元处取同值，比值是 $J(n,x)=2^n$。单位连通分支是 $n=0$ 的加法群，李代数交换，迹确为零；迹判据只直接推出该分支幺模，不能约束离散方向的模特征。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 左乘 $(t,v)$ 的雅可比为 $e^{tA}$ 在连续 $\mathbb R^k$ 方向上的行列式（另一方向为 $1$），即 $e^{t\operatorname{tr}A}$。所以 $e^{-s\operatorname{tr}A}|ds\,dw|$ 拉回时，分子中的 $s$ 变为 $t+s$，恰与这一雅可比抵消。右乘 $(s,w)$ 对 $(t,v)$ 的微分是块下三角矩阵，主对角块是 $1,I_k$；$v$ 分量随 $t$ 的变化不影响行列式。因此均匀的 $|dt\,dv|$ 为右 Haar 密度，在单位元处与左密度同值。两者比值 $J(t,v)=e^{t\operatorname{tr}A}$ 全为一当且仅当 $\operatorname{tr}A=0$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 用 (9.4) 的圆群版本，在权 $j$ 的坐标上积分 $\frac1{2\pi}\int_0^{2\pi}e^{i(j-1)\theta}\,d\theta$，仅 $j=1$ 给 $1$。所以 $P_1=\operatorname{diag}(0,0,1,1,0)$。固定子空间等于权零空间，为第二个基向量所张成。内积的 $(i,j)$ 元在群作用下会乘两个权一正一负的指数，若权不同，这个相位不恒为一，不变性迫使该元为零；相同权内相位相消。故矩阵只可在单重权的各对角块和权 $1$ 的 $2\times2$ 块中非零；这些块要求 Hermitian 正定，但后一个块不必对角。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 归一化平均是 $(I+r+r^2)/3$，对每个 $e_j$ 都给 $(e_0+e_1+e_2)/3$，所以固定投影矩阵的每项为 $1/3$。令 $\omega=e^{2\pi i/3}$，取
$$
v_k=\sum_{j=0}^2 \omega^{-kj}e_j,\qquad k=0,1,2 .
$$
循环换位后，按新下标重排得 $rv_k=\omega^k v_k$。这三个特征值彼此不同，故三个向量给一组基；每条特征线都是一维不可约分量，$v_0$ 所在的线就是固定空间。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 若一个非零不变复子空间中有非零向量 $v$，选它的一个非零坐标 $v_i$。绕第 $i$ 轴转半圈的矩阵 $D_i$ 在该方向取 $+1$、其余取 $-1$，故 $(I+D_i)v/2=v_ie_i$ 也在子空间中。适当的旋转把 $e_i$ 转到其他坐标轴，因而子空间含三条坐标线，只能是全空间。这证明不可约。它非平凡，所以固定空间为零，由命题 9.2 得 $\int R_{ij}\,d\mu(R)=0$。标准基在此为酉内积下的正交归一基，矩阵系数都实；代入 (9.2)，得到
$$
\int_{\operatorname{SO}(3)} R_{ij}R_{k\ell}\,d\mu(R)=\frac{\delta_{ik}\delta_{j\ell}}3.
$$

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 积群的归一化 Haar 密度是两密度的乘积（它双侧不变、积分为一）；因张量积矩阵的迹相乘，积表示的特征标为 $\chi_\rho(g)\chi_\sigma(h)$。其平方积分范数按 Fubini 分为两因子的平方范数之积，故为 $1$。由完全可约性与特征标正交，这个范数平方等于不可约重数的平方和；只有一个重数为一才可能等于 $1$，所以积表示不可约。

再比较 $\rho'\otimes\sigma'$，特征标内积也分成两对因子特征标的内积。它为 $1$ 恰在 $\rho\cong\rho'$ 且 $\sigma\cong\sigma'$ 时，否则为 $0$。两边都是不可约表示，所以这恰是两个积表示同构的条件。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 令 $m_\tau,n_\tau$ 为不可约代表 $\tau$ 在 $V,W$ 的重数。分解成不可约直和后，交织映射是各分量之间的交织矩阵；不同代表间的块为零，相同代表间每一个副本对贡献一个自由标量（用 Schur 引理）。故维数为 $\sum_\tau m_\tau n_\tau$。另一方面，展开 $\chi_V=\sum m_\tau\chi_\tau$、$\chi_W=\sum n_\tau\chi_\tau$，用正交性得积分同样是这个和。题中 $\dim\operatorname{Hom}_G(W,V)=2\cdot3+1\cdot4=10$，而 $\dim\operatorname{End}_G(V)=2^2+1^2=5$。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 对 $f(\theta)=e^{in\theta}$，(10.1) 给 $T_k f(\theta)=e^{in\theta}\int k(t)e^{-int}\,\mathrm dt/(2\pi)$。由于 $k(t)=1+(e^{it}+e^{-it})/2$，特征值在 $n=0$ 为一，在 $n=\pm1$ 为 $1/2$，其余为零。三个非零空间张成像；核是这三个模态的正交补，由圆群的 Fourier 完备性知没有其他方向被遗漏。故秩为三，且算子在正交基上的对角值为实数，等价地可用核的实偶对称性，得自伴。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 模平方给非负，$\theta$ 取反使有限和变成共轭，故偶对称。展开模平方为 $\sum_{j,\ell}e^{i(j-\ell)\theta}$，只有 $j=\ell$ 的 $N$ 项积分不为零，乘 $1/N$ 后为一。对 $\theta\ne0\bmod 2\pi$，几何级数与 $|1-e^{i\theta}|=2|\sin(\theta/2)|$ 给
$$
k_N(\theta)=\frac{\sin^2(N\theta/2)}{N\sin^2(\theta/2)}
\le \frac{1}{N\sin^2(\delta/2)}\quad(\delta\le|\theta|\le\pi).
$$
在卷积误差中写 $\int k_N(t)(f(\theta-t)-f(\theta))\,\mathrm dt/(2\pi)$。给定 $\epsilon>0$，用 $f$ 的一致连续性选 $\delta$，使内侧 $|t|<\delta$ 的差值绝对值至多 $\epsilon$，这部分总积分至多 $\epsilon$。外侧总积分至多 $2\|f\|_\infty/[N\sin^2(\delta/2)]$，随 $N$ 趋零。两界与 $\theta$ 无关，因此一致收敛。这里核只需把质量集中起来；在小区间外有少数零点不等于支撑缩在小区间内。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 单个矩阵元 $\rho_{ij}$ 的读数在 $\rho$ 处是 $E_{ji}/d_\rho$，在其他处为零。因此
$$
\widehat f(\rho)=\frac{3E_{21}-2E_{12}}{d_\rho},\qquad
\widehat f(\sigma)=\frac{I_{d_\sigma}}{d_\sigma}.
$$
第二式因为 $\chi_\sigma=\sum_i\sigma_{ii}$，其他块均为零。由 (10.2)，第一块贡献 $(9+4)/d_\rho$，第二块贡献 $d_\sigma(d_\sigma/d_\sigma^2)=1$，故 $\|f\|_2^2=13/d_\rho+1$。由于 $i\ne j$，第一块的两个矩阵元在 Hilbert–Schmidt 内积下正交，没有交叉项。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 矩阵 $\int\rho(a)^*\rho(x)\rho(a)\,\mathrm d\mu(a)$ 与所有 $\rho(b)$ 交换，由 Haar 不变性换元得出。按 Schur 引理它是标量矩阵，取迹不受共轭影响，故矩阵为 $\chi_\rho(x)I_{d_\rho}/d_\rho$，取第 $(i,j)$ 项得
$$
C f(x)=\mathbf1_{\{i=j\}}\frac{\chi_\rho(x)}{d_\rho}.
$$
对一般连续 $f$，将 $x$ 换成 $b^{-1}xb$，在 $a^{-1}b^{-1}xba=(ba)^{-1}x(ba)$ 中用 $ba$ 换元，知 $Cf$ 在共轭下不变。若一个函数本已在共轭下不变，则每项被积函数都等于该函数在 $x$ 的值，故 $C$ 不再改变它。两点合起来给 $C^2=C$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 以第二种卷积写法，$(f*g)(x)=\int f(a)g(a^{-1}x)\,\mathrm d\mu(a)$。在 Fourier 积分中交换积分再令 $x=ay$，得 $\rho(ay)^*=\rho(y)^*\rho(a)^*$，由 Haar 不变性和矩阵乘法可分离为
$$
\int\!\!\int f(a)g(y)\rho(y)^*\rho(a)^*\,\mathrm d\mu(y)\,\mathrm d\mu(a)
=\widehat g(\rho)\widehat f(\rho).
$$
例如 $\widehat f(\rho)=E_{21}/d_\rho$、$\widehat g(\rho)=E_{12}/d_\rho$，其余块为零。因此 $f*g$ 的 $\rho$ 块为 $E_{11}/d_\rho^2$，而 $g*f$ 为 $E_{22}/d_\rho^2$。由 (10.2) 得 $f*g=\rho_{11}/d_\rho$、$g*f=\rho_{22}/d_\rho$；这两个等式也逐点成立，因为两边连续。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 配对角度 $\theta$ 和 $\pi-\theta$ 时，$\sin^2\theta$ 不变而 $t$ 变为 $-t$，所以一、三阶矩都为零。由 $\chi_2=t^2-1$ 和 $\int\chi_2=0$ 得 $\int t^2=1$。再用 $t^2=\chi_0+\chi_2$、两项正交且范数均为一，得 $\int t^4=\|\chi_0+\chi_2\|_2^2=2$。故所求顺次为 $0,1,0,2$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 对 $0<\theta<\pi$，$2\cos\theta\sin((n+1)\theta)=\sin((n+2)\theta)+\sin(n\theta)$，除以 $\sin\theta$ 得递推，两端由连续性成立。$t=\chi_1$，$t^2=\chi_2+\chi_0$；于是 $t^3=t(\chi_2+\chi_0)=\chi_3+2\chi_1$。由推论 11.3，$\rho_3$ 块是 $I_4/4$、$\rho_1$ 块是 $2I_2/2=I_2$，其余块都为零。不应把特征标展开的系数原样作为矩阵的对角元素；这里还必须除以维数。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 记 $v=\min(m,n)$。对 $0<\theta<\pi$，乘上 $2\sin^2\theta$ 后，候选右边的特征标和为
$$
\sum_{j=0}^{v}\Big(\cos((m+n-2j)\theta)-\cos((m+n-2j+2)\theta)\Big)
=\cos((m-n)\theta)-\cos((m+n+2)\theta).
$$
第一步用两正弦的积化和差关系，第二步中间项抵消，且 $m+n-2v=|m-n|$。这与 $2\sin^2\theta\,\chi_m\chi_n$ 相同，同样由两个正弦的乘积公式得到。在角度两端用连续性延拓。张量积的迹是迹的乘积，所以两侧表示的特征标相等。按第九章的完全可约性和第十一章的列表，任何因子都是某个 $V_k$；与 $\chi_k$ 作内积能唯一读出该因子在两侧的重数。故两侧确实同构，不能只从维数或某个群元素处的迹相等推出。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 由 $t=2\cos\theta$，$|\mathrm dt/\mathrm d\theta|=2\sin\theta$ 在 $0<\theta<\pi$ 成立，故换元后的密度是
$$
p(t)=\frac{\sqrt{4-t^2}}{2\pi}\mathbf1_{\{-2<t<2\}}.
$$
两端无原子，因为 Haar 角度分布连续。事件 $t>1$ 等价于 $0\le\theta<\pi/3$，因此概率为
$$
\frac2\pi\int_0^{\pi/3}\sin^2\theta\,\mathrm d\theta
=\frac13-\frac{\sqrt3}{4\pi}.
$$
这里只对类函数的迹这一读数改变量，不能把另一个方向坐标的分布也直接当成角度均匀。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 第七章给双覆盖的核 $\{I,-I\}$。在 $V_n$ 上，$-I$ 每个张量因子作用为 $-1$，故它的作用为 $(-1)^nI$。下降到商群的充要条件是核的作用平凡：必要性显然，充分性由令商元素的作用等于任一原像的作用来构造，且覆盖为商映射所以所得作用连续。由此恰为偶数 $n$ 可下降。满射拉回不改变不变子空间，因此任一 $\operatorname{SO}(3)$ 的连续有限维复不可约表示拉回后仍不可约，只能是某个 $V_n$；它在核上平凡，所以 $n$ 为偶数。反过来这些下降表示不可约且两两不同构，否则拉回会与定理 11.2 矛盾。三维旋转角 $\varphi$ 可取 $\operatorname{SU}(2)$ 的一个升举角 $\theta=\varphi/2$，因为双覆盖把四元数角变为两倍的转角；$V_2$ 的特征标为 $e^{2i\theta}+1+e^{-2i\theta}=1+2\cos\varphi$，也不受换另一个升举影响。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 写 $b=e^{i\theta}$，直接相乘给
$$
[X,D]=\begin{pmatrix}0&(b-1)w\\(b-1)\bar w&0\end{pmatrix},
\qquad
D^*[X,D]=\begin{pmatrix}0&(b-1)w\\(1-\bar b)\bar w&0\end{pmatrix}.
$$
后者的下三角项确为上三角项的负共轭。因而独立复坐标被乘以 $b-1$，面积乘 $|b-1|^2=2-2\cos\theta$。对 $b=-1$，坐标被乘 $-2$，面积乘 $4$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 取出现至少两次的特征值为 $z$。若另有特征值 $w$，设其单位特征向量为 $v$。酉矩阵正规，特征正交分解给它在 $v^\perp$ 上乘 $z$、在 $\mathbb C v$ 上乘 $w$，所以是 $zI+(w-z)vv^*$。若三个特征值都为 $z$，取 $w=z$，任意单位 $v$ 都可。$vv^*$ 只依赖直线 $[v]$；这些直线由复射影平面 $\mathbb{CP}^2$ 参数化，三个标准坐标片都是两复维。故这些矩阵是 $\mathbb T^2\times\mathbb{CP}^2$ 的光滑像，实维至多 $2+4=6$，小于 $\dim_{\mathbb R}\mathrm U(3)=9$。用正文的低维小立方覆盖估计，像对于体积从而 Haar 测度为零。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 有向角差模 $2\pi$ 的密度为 $(1-\cos t)/(2\pi)$。较短弧不超过 $a$ 等价于 $t\in[0,a]\cup[2\pi-a,2\pi]$。两个区间除端点外不交，并且密度关于 $0$ 对称，所以所求概率为
$$
2\int_0^a\frac{1-\cos t}{2\pi}\,\mathrm dt=\frac{a-\sin a}{\pi}.
$$
在 $a=0$ 与 $\pi$ 分别得到 $0$ 与 $1$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 给任意 $b\in\mathbb T$，用 $E=\operatorname{diag}(b,1,\ldots,1)$ 左乘，$EU$ 与 $U$ 同分布，且 $\det(EU)=b\det U$。故 $\det U$ 的分布对所有圆周转动不变，只能是圆周上的均匀概率测度。直接积分 $e^{ik\theta}$ 即得 $k=0$ 时为 $1$，整数 $k\ne0$ 时为 $0$；函数在圆周上从不遇到零，负次幂也有定义。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 若 $a\ne b$，通过在左侧乘一个把第 $a$ 行乘以 $-1$、其余行不动的酉对角矩阵，$\mathbb E(U_{aa}\overline{U_{bb}})$ 变号，故为零。对固定一列，左侧的置换矩阵使这一列中每个元素的模平方有同一期望，而列的模平方总和为 $1$，故每个模平方的期望为 $1/n$。所以 $\mathbb E|\operatorname{tr}U|^2=\sum_a\mathbb E|U_{aa}|^2=1$。又 $|z_a|=1$，展开两侧得
$$
\sum_{a<b}|z_a-z_b|^2=n\sum_{a=1}^n|z_a|^2-\left|\sum_{a=1}^n z_a\right|^2
=n^2-|\operatorname{tr}U|^2 .
$$
取期望得到 $n^2-1$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 设 $d=\lambda_1-\lambda_2\ge0$。分子为 $z_1^{\lambda_1+1}z_2^{\lambda_2}-z_2^{\lambda_1+1}z_1^{\lambda_2}$，分母为 $z_1-z_2$，故
$$
s_\lambda(z_1,z_2)
=(z_1z_2)^{\lambda_2}\frac{z_1^{d+1}-z_2^{d+1}}{z_1-z_2}
=(z_1z_2)^{\lambda_2}\sum_{j=0}^d z_1^{d-j}z_2^j.
$$
右侧在 $z_1=z_2=z\in\mathbb T$ 有值 $(d+1)z^{\lambda_1+\lambda_2}$，这也是 Laurent 多项式延伸的取值。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 在行列式的第 $j$ 列提取因子 $z_j^h$，同样等于把每个行指数都加 $h$。因此 $(\det U)^h s_\mu(U)=s_{\mu+(h,\ldots,h)}(U)$，后一个指标仍弱递减。因为 $|z_j|=1$，只要用 Laurent 幂，负的 $h$ 不产生奇点。定理 13.1 的正交性给积分为 $1$ 当且仅当 $\lambda=\mu+(h,\ldots,h)$，其余为 $0$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** $V=D_{(2,1,0)}$。在 (13.2) 中把三个位置分别加 $2$，得 $D_{(4,1,0)}+D_{(2,3,0)}+D_{(2,1,2)}$。第二项交换前两行为 $-D_{(3,2,0)}$，第三项有两相同行而为零。除以 $V$ 并将两个递减指数列分别逐位置减去基线 $(2,1,0)$，得到
$$
\operatorname{tr}(U^2)=s_{(2,0,0)}(U)-s_{(1,1,0)}(U).
$$
两函数单位范数且正交，故均方为 $2$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 记 $p_m=\operatorname{tr}(U^m)$。由定理 13.2，$\mathbb EZ=0$ 且 $\mathbb E|Z|^2=\sum_{m=1}^M|c_m|^2\min(m,n)$。对任意正 $m,l$，乘中央标量 $cI$ 会给 $p_mp_l$ 乘 $c^{m+l}$；选择这个幂不为 $1$ 的 $c$，由 Haar 不变性得 $\mathbb E[p_mp_l]=0$，故 $\mathbb E Z^2=0$。用 $\operatorname{Re}Z=(Z+\bar Z)/2$ 展开方差，所得为
$$
\operatorname{Var}(\operatorname{Re}Z)=\tfrac12\sum_{m=1}^M|c_m|^2\min(m,n).
$$

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 令 $e_k(z)$ 为所有 $k$ 个不同变量之积的和。逐项展开 $V$，再乘 $e_k$，相当于在每项中选择 $k$ 个不同列；该项中的列通过置换与行一一对应。因此 $e_kV$ 等于把基线指数中的 $k$ 个不同位置各加 $1$，对所有位置选择求行列式之和。若选择了第 $i>1$ 行但没有选第 $i-1$ 行，则被抬高的第 $i$ 行指数与其上行相等，行列式为零。故唯一非零选择恰为前 $k$ 行；其指数仍严格递减，商为 $s_{(1^k,0^{n-k})}$，其中 $1^k$ 表示连续 $k$ 个 $1$。由 $\det(I+tU)=\prod_j(1+tz_j)=\sum_{k=0}^n t^k e_k(z)$，以及这些函数的单位范数与相互正交，平方积分即得 $\sum_{k=0}^n |t|^{2k}$。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解答。** $p=1,q=2$，故 $j=0,1$。当 $j=0$ 时 $h_0=u_1u_2^2$，最高权为 $3$；末项是 $F^3h_0=3!v_1v_2^2$，再下一项为零。当 $j=1$ 时 $h_1=Du_2$，最高权为 $1$；因 $FD=0$，末项为 $Fh_1=Dv_2$，$F^2h_1=0$。两条链分别给 $V_3$ 和 $V_1$，维数和 $4+2=6$，等于原张量积的 $2\cdot3$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解答。** 直接求导得
$$
F(u_1u_2)=v_1u_2+u_1v_2,\qquad
F^2(u_1u_2)=2v_1v_2,\qquad F^3(u_1u_2)=0.
$$
这三项都在交换两组变量时不变，可以取 $u_1u_2,v_1u_2+u_1v_2,v_1v_2$ 作对称部分的基。$D=u_1v_2-v_1u_2$ 是反对称部分的基。因为同时作用的矩阵行列式为 $1$，反对称部分上的群作用是平凡的。对称部分是最高权 $2$ 的三维不可约，显然不是平凡作用：仅对角圆周作用就不固定权 $2$ 的 $u_1u_2$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解答。** $V_3\otimes V_3$ 中由 $j=0,1,2,3$ 依次得到 $V_6,V_4,V_2,V_0$。交换标量为 $(-1)^j$，故 $\operatorname{Sym}^2V_3\simeq V_6\oplus V_2$，维数 $7+3=10$；$\bigwedge^2V_3\simeq V_4\oplus V_0$，维数 $5+1=6$。$V_3$ 是四维空间，两个维数分别是 $4\cdot5/2$ 和 $4\cdot3/2$，相加为 $16$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解答。** (14.3) 从 $|2-1|=1$ 到 $2+1=3$，所以 $U_2\otimes U_1\simeq U_1\oplus U_2\oplus U_3$。三项维数为 $3,5,7$，总和 $15$，等于 $(2\cdot2+1)(2\cdot1+1)$。一个不变向量会张成平凡的 $U_0$ 模，但分解中没有 $U_0$，故不变子空间为零。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解答。** 不变张量对应等变映射 $V_r^*\to V_p\otimes V_q$。有限维不可约表示的对偶仍不可约：若对偶中有非零真不变子空间，其在原空间中的零化子也是非零真不变子空间。因维数 $r+1$ 在第十一章的不可约列表中只对应 $V_r$，故 $V_r^*\simeq V_r$。Schur 引理与 (14.1) 于是给出：当且仅当 $|p-q|\le r\le p+q$ 且 $p+q-r$ 为偶数，不变空间为一维，其余为零。

在一维情形，令 $D_{ij}=u_i v_j-v_i u_j$，构造
$$
D_{12}^{(p+q-r)/2}D_{13}^{(p+r-q)/2}D_{23}^{(q+r-p)/2}.
$$
指数由三角不等式与奇偶保证为非负整数；分别把含各组变量的两项指数相加，所得次数为 $p,q,r$。每个行列式独立地在同时群作用下保持，且其乘积在多项式整环中非零。因此这正是一个不变空间生成元。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解答。** $\Delta Z^2=2$、$\Delta r^2=6$，所以
$$
Z^2=\bigl(Z^2-r^2/3\bigr)+r^2/3 .
$$
括号内为二次调和部分，末项是 $r^2$ 乘常数。又 $\Delta Z^3=6Z$，而 (15.2) 取 $j=d=1$ 得 $\Delta(r^2Z)=10Z$，所以
$$
Z^3=\bigl(Z^3-3r^2Z/5\bigr)+3r^2Z/5.
$$
括号内为三次调和多项式，$Z$ 自身为一次调和多项式。唯一性由命题 15.1 保证，不是任取一个低次项都可以。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解答。** 可取 $XY,XZ,YZ,X^2-Y^2,2Z^2-X^2-Y^2$。前三式二阶同变量导数全零，两条对角式的 Laplace 导数相消；比较交叉项与后三个平方的系数可知五式线性无关，故已成基。对圆周作用，另一组基为
$$
u^2,\quad uZ,\quad 2Z^2-uv,\quad vZ,\quad v^2 .
$$
这里 $uv=X^2+Y^2$，所以中间项也调和，其他项直接消去二阶导。五个权依次为 $-2,-1,0,1,2$，各不相同，因此同样线性无关。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解答。** $K_1(\xi,\omega)=1+\xi\cdot\omega$，故 $T_1 1=1$，因为归一化面积下坐标积分为零。若 $f(\omega)=\omega_i$，则
$$
T_1f(\xi)=\sum_{j=1}^3 \xi_j\int_{S^2}\omega_j\omega_i\,d\sigma(\omega)=\xi_i/3.
$$
积分等于 $\delta_{ij}/3$：面积测度关于坐标镜像对称，异坐标积积分为零；三项同坐标平方由旋转对称相等且和恒一。$\xi_i$ 已经在 $\mathscr Y_1$ 内，真正的正交投影必须保持它不变，而 $T_1$ 把它缩为三分之一，因此不是所问的正交投影。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解答。** 由练习 15.1，直接整理
$$
fh=Z^3-r^2Z/3
=\bigl(Z^3-3r^2Z/5\bigr)+\frac{4}{15}\,r^2Z .
$$
限制到球面，前项是三次球谐，后项是 $(4/15)Z$，为一次球谐。一般地，一次和二次齐次代表的乘积是 $P_3$ 的元素，而 $P_3=\mathcal H_3\oplus r^2\mathcal H_1$，限制以后目标只有 $U_3,U_1$ 两种类型。逐点相乘与旋转作用交换，故定义等变映射 $U_1\otimes U_2\to U_3\oplus U_1$。第十四章告诉我们源还含 $U_2$，但目标没有与它同构的不可约分量，由 Schur 引理，其像必为零。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解答。** 对任意 $f\in L^2(S^2,\sigma)$，
$$
\int_{S^2} Q_\ell(\xi,\omega)f(\omega)\,d\sigma(\omega)
=\sum_j e_j(\xi)\langle f,e_j\rangle,
$$
正是投到 $\mathscr Y_\ell$ 的正交投影。换一组正交归一基等于对基向量施加酉矩阵，展开核中的两个求和，酉矩阵与其共轭的内积消为 Kronecker 符号，所以核逐点不变。旋转也送一组正交归一基到另一组，因此 $Q_\ell(g\xi,g\omega)=Q_\ell(\xi,\omega)$。在对角线上，旋转能把任一点送到另一个点，故对角值常数；它的积分是 $\sum_j\int |e_j|^2\,d\sigma=2\ell+1$，由归一化便知常值 $2\ell+1$。当 $\ell=1$，由上一题的面积积分可取 $e_j(\xi)=\sqrt3\,\xi_j$，故 $Q_1(\xi,\omega)=3\,\xi\cdot\omega$。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 指数列为 $\lambda+\delta^{(3)}=(5,2,-1)$，故
$$
\dim V_\lambda=(5-2)\frac{5-(-1)}2(2-(-1))=27.
$$
对所有特征坐标同时乘 $c$，分子各项的总次数是 $|\lambda+\delta^{(3)}|$，分母为 $|\delta^{(3)}|$，差为 $|\lambda|=3$。因此中心元素 $cI$ 作用为 $c^3$。将 $\lambda$ 每项加一得到 $(4,2,0)$；在交替分子的每列提出相应的坐标一次，便知 $s_{(4,2,0)}=(z_1z_2z_3)s_\lambda$，所以 $V_\lambda\cong V_{(4,2,0)}\otimes(\det)^{-1}$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 在第 $j$ 列提出 $1+t z_j$，得 $D_{\delta^{(n)}}\prod_j(1+t z_j)$，其中 $t^k$ 的系数是 $D_{\delta^{(n)}} e_k$。另一方面，逐行展开行列式，某一项对应选 $k$ 行并将其指数各升一。如果某行 $i>1$ 被选而上一行没选，那么两行的指数都成了 $n-i+1$，行列式为零。因此非零项只能选择最上面连续的 $k$ 行，得到 $D_{\delta^{(n)}+(1,\ldots,1,0,\ldots,0)}$，且不需要任何行交换。约去分母给出 $e_k=s_{(1,\ldots,1,0,\ldots,0)}$。它是外幂的特征标，故这就是外幂的最高权。

标准表示的对偶特征标是 $\sum_jz_j^{-1}=e_{n-1}/e_n$，即第 $n-1$ 外幂的特征标再乘行列式的逆。将其最高权每项减一，得到 $(0,\ldots,0,-1)$。这也适用于 $n=1$，此时 $e_0=1$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 设 $N=n(n-1)/2$，$a_i=\lambda_i+n-i$，及 $\lambda'_i=-\lambda_{n+1-i}$。将 $z$ 换成 $z^{-1}$ 先使分子指数成为 $-a_i$；反转各行后，指数变为 $-a_{n+1-i}$，并得到一个符号 $(-1)^N$。再把每个指数加 $n-1$，就是 $\lambda'_i+n-i$，这相当于在分子乘 $\prod_j z_j^{n-1}$。分母对应 $\lambda=0$，反转后同样得到符号 $(-1)^N$ 和同一坐标乘积；坐标乘积、符号都相消。因此 $s_\lambda(z^{-1})=s_{\lambda'}(z)$。对角群上的对偶特征标是原特征标把各权取逆，故 $V_\lambda^\ast\cong V_{\lambda'}$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** (16.2) 的每个因子至少为一，且若 $\lambda_i>\lambda_j$，该项严格大于一。因此维数为一当且仅当各坐标相等；同减这个整数即化为平凡表示，所以这些恰是行列式的整数幂。

对 $n=3$，记 $u=\lambda_1-\lambda_2,\ v=\lambda_2-\lambda_3$，均非负整数，则
$$
\dim V_\lambda=\frac{(u+1)(v+1)(u+v+2)}2 .
$$
若 $u+v=0$，维数为一；若 $u+v=1$，维数为三。若 $u+v\ge2$，则 $(u+1)(v+1)\ge u+v+1\ge3$ 且另一因子至少为 $4$，维数至少六。故没有二维不可约；三维只在差分为 $(1,0)$ 或 $(0,1)$，即标准表示或其二次外幂，分别允许任意行列式扭曲。后者是标准表示的对偶再张量行列式，因此也可说是标准表示及其对偶的全部行列式扭曲。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 令 $\delta=\delta^{(n)}$。先将 $e_1D_\delta$ 按 (13.2) 展开，只有第一行加一不撞到上一行，故得到 $D_{\delta+(1,0,\ldots,0)}$。再乘一次 $e_1$，指数可以在第一行再升一，或在第二行升一；其他行升一都与上一行重合。两个非零结果已严格递减，所以无排序符号，约去分母得到
$$
e_1^2=s_{(2,0,\ldots,0)}+s_{(1,1,0,\ldots,0)}.
$$
第二项是 $\bigwedge^2 V_0$ 的特征标。交换两个张量因子把 $V_0\otimes V_0$ 分为对称和交替两部分，故 $\operatorname{Sym}^2 V_0$ 的特征标为第一项，其最高权为 $(2,0,\ldots,0)$。维数乘积只剩 $i=1$ 的各对，给
$$
\prod_{j=2}^{n}\frac{j+1}{j-1}=\frac{n(n+1)}2,
$$
和对称二次单项式的数目一致。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 第一圆周的整数 $\mu$ 必在 $-1\le\mu\le2$，各值一次。因 $|\lambda|=1$，第二圆周指数为 $1-\mu$，所以四个权是
$$
z^{-1}t^2,\qquad t,\qquad z,\qquad z^2t^{-1}.
$$
不能把 $1-\mu$ 强行看成非负的次数；原表示含负的最高权坐标。事实上这个表示是三次对称幂张量 $(\det)^{-1}$，同时把两个坐标指数各降一，就给出同一组权。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 第二行须有 $1\le\mu_1\le3$ 而 $\mu_2=1$ 固定。故分量依次是
$$
V_{(1,1)}\boxtimes\mathbb C_{3},\qquad
V_{(2,1)}\boxtimes\mathbb C_{2},\qquad
V_{(3,1)}\boxtimes\mathbb C_{1}.
$$
其中圆周指数等于 $5-|\mu|$。三项维数是 $1,2,3$，和为六。由第十六章，原指数列 $(5,2,1)$ 的维数乘积为 $(5-2)(5-1)(2-1)/2=6$，与分支计算一致。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** $\mu$ 可以是 $(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)$，其允许的底行数依次为 $2,1,3,2,4,3$，故交错表总数为 $15$。要求权 $z_1 z_2^2 z_3$ 时，第一个行和必须为 $1$，第二个必须为 $1+2=3$，第三个确为 $4$。因此可用的整行序列只剩
$$
(3,1,0)\succ(2,1)\succ(1),\qquad
(3,1,0)\succ(3,0)\succ(1).
$$
其中两条的底行 $1$ 都落在第二行的两端之间，所以权重数为二；这也解释了限制每次无重为什么不妨碍最后的一个环面权出现多次。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 乘 $(\det)^q$ 将顶行改为 $\lambda+q(1,\ldots,1)$，因为交替分子每列提出 $z_j^q$。于是每个交错允许区间整体平移 $q$，新第二行为 $\mu+q(1,\ldots,1)$，圆周指数同时由
$$
|\lambda|+nq-\bigl(|\mu|+(n-1)q\bigr)=|\lambda|-|\mu|+q
$$
给出，符合行列式在分块对角群上的分解。标准 $\mathrm U(3)$ 表示的对偶对应 $\lambda=(0,0,-1)$。其第二行只能是 $(0,0)$ 或 $(0,-1)$，相应末坐标权为 $-1,0$，故分解为
$$
V_{(0,0)}\boxtimes\mathbb C_{-1}
\ \oplus\ V_{(0,-1)}\boxtimes\mathbb C_{0}.
$$
这正是第三坐标的对偶直线以及前两坐标的标准对偶。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** $\mathrm U(n-1)$ 的不变子空间只能来自平凡分量 $\mu=(0,\ldots,0)$。它交错于 $\lambda$ 当且仅当对每个 $i<n$ 有 $\lambda_i\ge0\ge\lambda_{i+1}$，即
$$
\lambda_1\ge0,\qquad \lambda_2=\cdots=\lambda_{n-1}=0,\qquad \lambda_n\le0
$$
（$n=2$ 时中间没有条件）。若满足，不变子空间维数为一，因分支无重；末坐标圆周的指数是 $|\lambda|=\lambda_1+\lambda_n$。$\lambda=(2,1,0)$ 有非零中间坐标，故无不变向量；$\lambda=(2,0,-1)$ 满足条件，得到一条权为 $1$ 的不变线，即末坐标 $t$ 作用为乘 $t$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

由矩阵单位轨道计数，$\dim\mathcal U=\binom{4+3-1}{3}=20$。若 $\sum_\sigma a_\sigma P_\sigma=0$，限制到那三个仅在一个位置放 $e_2$、其余放 $e_1$ 的基张量。把该位置从 $i$ 送到 $j$ 的恰有两个置换；若一个是 $\sigma$，另一个就是 $\sigma\tau$，其中 $\tau$ 交换除 $i$ 外的两个位置。相应矩阵元为零给出 $a_{\sigma\tau}=-a_\sigma$。当 $i$ 遍历三个位置，这对任意对换 $\tau$ 成立，故由所有对换生成 $S_3$，必 $a_\sigma=\operatorname{sgn}(\sigma)a_1$。而带符号总和确实为零，因为每个三位置基张量必重复一个基向量。关系空间一维，$\dim\mathcal S=5$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

对称块的基由 $e_i\otimes e_i$ 与 $e_i\otimes e_j+e_j\otimes e_i$（$i<j$）组成，维数 $n(n+1)/2$；交替块用 $e_i\otimes e_j-e_j\otimes e_i$（$i<j$），维数 $n(n-1)/2$。当 $n=2$，交替块由 $e_1\otimes e_2-e_2\otimes e_1$ 张成；施加 $U^{\otimes2}$ 后，$e_1\otimes e_2$ 的系数为 $U_{11}U_{22}-U_{12}U_{21}=\det U$，而其余系数由交替性定下。因此它是一维行列式表示。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

对任一 $U\in\mathrm U(n)$，取模为一的 $z$ 使 $z^n=\det U$，则 $S=z^{-1}U\in\mathrm{SU}(n)$，且 $U^{\otimes r}=z^r S^{\otimes r}$。乘标量不影响能否交换，而且酉群每个张量算子已在特殊酉群的复线性张成中。两群的张成与交换代数遂相同。可是被一个算子族逐点固定与被其每个元素的任意标量倍固定不同。具体地，在 $r=n$，非零全交替张量 $\sum_{\sigma\in S_n}\operatorname{sgn}(\sigma)e_{\sigma(1)}\otimes\cdots\otimes e_{\sigma(n)}$ 被 $U^{\otimes n}$ 乘 $\det U$，由展开行列式可见。因此它被特殊酉群固定，却不被一般酉矩阵固定。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

两个子空间分别为 $(\bigwedge^2 V)\otimes V$ 和 $V\otimes(\bigwedge^2 V)$ 在张量空间中的像，均为二维；按第 2 题 $\bigwedge^2 V$ 带行列式作用，所以两块的表示都是 $\det\otimes V$。交集的向量被 $(12),(23)$ 都乘 $-1$。这两个对换生成 $S_3$，故这样的向量全交替；但在两个基向量的三重张量中，各基张量总有重复，交替张量必为零。于是两块之和为直和，维数 $4$。两块分别与全对称空间正交，因为各自和全对称空间属于某次自伴翻转的相反特征值。全对称空间由按 $e_2$ 出现次数 $0,1,2,3$ 形成的四个轨道和张成，维数 $4$，它的正交补正好就是这一直和。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

固定前 $r-1$ 个输入基向量，补末位置 $e_u$ 后作置换，然后取与末位置 $e_u$ 的内积，对 $u=1,\ldots,n$ 求和。若 $r$ 不动，则每个 $u$ 存活，对前面已实施 $P_{\widehat\sigma}$，所以得到 $nP_{\widehat\sigma}$。若 $r$ 非不动点，设 $\sigma(a)=r,\ \sigma(r)=b$，其中 $a,b\le r-1$。输出末位置是原位置 $a$ 的基向量，所以只有与它相同的那个 $u$ 存活。此 $e_u$ 已被送到位置 $b$，恰相当于删去 $r$ 后把原来的 $a$ 直接送到 $b$，其余移动不变，得到 $P_{\widehat\sigma}$。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

对第一式，$\mathbf i=\mathbf j=(1,1)$，故两个行置换都保留；$\mathbf a=\mathbf b=(1,2)$ 使列端只保留恒等。取 $G^{-1}$ 第一列的两项相加，得 $(1-1/n)/(n^2-1)=1/[n(n+1)]$。对第二式，行和列都为 $(1,2)$，两端都只保留恒等，得 $1/(n^2-1)$。同理，若同一列而不同行，矩 $1/[n(n+1)]$ 不变，这时是两个列置换与一个行置换。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

第一、二行正交给 $\sum_{a=1}^n U_{1a}\overline{U_{2a}}=0$。乘 $U_{22}\overline{U_{12}}$ 并取期望，$a=2$ 的项是 $1/[n(n+1)]$。所有 $a\ne2$ 的项在置换非第 2 列后，均与 $a=1$ 项同值，因此
$$
 0=\frac{1}{n(n+1)}+(n-1)\mathbb E[U_{11}U_{22}\overline{U_{12}}\overline{U_{21}}],
$$
得到所求 $-1/[n(n^2-1)]$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

令 $N=r!$，$G={\bf1}{\bf1}^\mathsf T$，在全一列方向的唯一非零特征值是 $N$。相应正交投影为 ${\bf1}{\bf1}^\mathsf T/N$，所以 $G^\dagger={\bf1}{\bf1}^\mathsf T/N^2$。两个端点都只含索引 $1$，所有 $\delta$ 都为 1，双重和有 $N^2$ 项，各等于 $1/N^2$，得到 1。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

令 $u$ 为六维全一列，$v_\sigma=\operatorname{sgn}(\sigma)$。两列正交，平方范数都为 $6$。记相应投影为 $P=u u^\mathsf T/6$、$Q=v v^\mathsf T/6$。Gram 的对角元为 $8$；相对置换是对换时为 $4$，是三循环时为 $2$。不同位置的相对置换奇偶性由 $v_\sigma v_\tau$ 给出，于是逐项核对得
$$
 G=6I+18P-6Q.
$$
在 $\operatorname{im}P,\operatorname{im}Q,\operatorname{im}(I-P-Q)$ 上分别为 $24,0,6$，所以 $G^\dagger=P/24+(I-P-Q)/6$。取四组长度为 $3$ 的全 $1$ 索引，相应两列都为 $u$，故该矩等于 $u^\mathsf T G^\dagger u=6/24=1/4$。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

每一行之和为 $F_r(n)=\sum_{\sigma\in S_r}n^{c(\sigma)}$。从 $S_r$ 的置换添入 $r+1$ 时，可以把它单独写成新循环，多一个因子 $n$；也可以插在已有 $r$ 个字母之一的后面，循环总数不变。这些操作可由删去新字母唯一逆转，所以 $F_{r+1}(n)=(n+r)F_r(n)$，而 $F_1(n)=n$。全一列是 $G$ 的特征向量，特征值 $F_r(n)>0$，无论其他特征值中有无零，都有 $G^\dagger{\bf1}={\bf1}/F_r(n)$。四组全 $1$ 索引代入积分公式，得到
$$
 \mathbb E|U_{11}|^{2r}
  =\frac{r!}{F_r(n)}
  =\frac{r!}{n(n+1)\cdots(n+r-1)}.
$$

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解。** $U=e^{i\theta}$，其角切向量由 $X=i$ 给出，$-\operatorname{Re}(i^2)=1$，即度量为 $d\theta^2$。空乘积 $W=1$，$\rho_1=0$，$\delta=e^{i\rho_1\theta}=1$。所以 $L_{\mathrm{rad}}=\partial_\theta^2$ 且 $\Delta e^{im\theta}=-m^2 e^{im\theta}$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解。** 由 $\partial_{\theta_1}=(\partial_a+\partial_b)/2$、$\partial_{\theta_2}=(\partial_a-\partial_b)/2$，二次项为 $\tfrac12(\partial_a^2+\partial_b^2)$，余切项为 $\cot b\,\partial_b$。此时 $\rho=(1/2,-1/2)$，$|\rho|^2=1/2$，$\delta=2i\sin b$。它与 $a$ 无关，所以 $\Delta_\theta\delta=\tfrac12\partial_b^2\delta=-\delta/2$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解。** 记 $z_j=e^{i\theta_j}$。对 $f=\sum_j z_j$，平直二次微分给 $-f$。在一对正则角 $j,k$ 上，$i(z_j-z_k)\cot((\theta_j-\theta_k)/2)=-(z_j+z_k)$，因为 $z_j-z_k=2i e^{i(\theta_j+\theta_k)/2}\sin((\theta_j-\theta_k)/2)$。每个 $z_j$ 在所有配对中出现 $n-1$ 次，故 $L_{\mathrm{rad}}f=-f-(n-1)f=-nf$。等式两边作为群上的函数光滑，所以碰撞点也成立。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解。** 对角限制为 $f=e^{im\sum_j\theta_j}$，对每个角的一阶导数都是 $imf$，所以每个 $(\partial_{\theta_j}-\partial_{\theta_k})f=0$。平直二阶微分之和是 $-nm^2 f$；径向结论由光滑性延到全群。这个函数只看总角，不看任何差角，因而不受差角方向的漂移项影响。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解。** 写 $a=(\theta_j+\theta_k)/2$、$b=(\theta_j-\theta_k)/2$。$f=\sum_l\cos\theta_l$ 给 $\partial_{\theta_j}f-\partial_{\theta_k}f=-\sin(a+b)+\sin(a-b)=-2\cos a\sin b$。乘以 $\cot b$ 等于 $-2\cos a\cos b=-(\cos\theta_j+\cos\theta_k)$，右式没有除法，且是周期的。故两角在圆周相撞到角 $\theta$ 时，该项趋于 $-2\cos\theta$；用其他角度提升计算也一样。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解。** 给 $\lambda$ 每项加 $q$ 等于从分子行列式的第 $j$ 行提出 $e^{iq\theta_j}$，所以新特征标是 $(\det U)^q\chi_\lambda(U)$。平方差为
$$
E_{\lambda+q(1,\ldots,1)}-E_\lambda
=2q\sum_j(\lambda_j+\rho_j)+nq^2
=2q\sum_j\lambda_j+nq^2.
$$
$\sum_j\rho_j=0$，但 $\sum_j\lambda_j$ 随起始中心权变化，故即使固定 $q$，增量也不总相同，甚至可以为负，例如从 $\lambda=(1,\ldots,1)$ 用 $q=-1$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解。** 令 $k=k_t^{(1/2)}$。行列式等于
$$
k(\theta_1-\varphi_1)k(\theta_2-\varphi_2)
-k(\theta_1-\varphi_2)k(\theta_2-\varphi_1).
$$
$\theta_1$ 加 $2\pi$ 后，第一行两项都变号；$\delta(\theta)=2i\sin((\theta_1-\theta_2)/2)$ 也变号，商不变。反之，若用整数频率，分子不会随单角的整圈移动而变号，而分母会。不能用分子恒零来挽救这种替换：取 $\theta=\varphi=(0,\pi)$，整数频率的行列式为 $k_t^{(0)}(0)^2-k_t^{(0)}(\pi)^2>0$，因为两个量的差与和分别是正的奇频和、偶频和乘二。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解。** 绝对一致收敛允许先展开两个级数再积分。由 $\int \overline{\chi_\lambda(V)}\chi_\mu(V)\,dV=\mathbf 1_{\lambda=\mu}$，积分只剩
$$
\sum_\lambda e^{-(s+t)E_\lambda}\chi_\lambda(U)\overline{\chi_\lambda(W)}
=K_{s+t}(U,W).
$$
当 $W=\mathrm{Id}$，$\chi_\lambda(\mathrm{Id})$ 是矩阵表示的实正整数维数，因此 $K_t(U,\mathrm{Id})$ 中 $\chi_\lambda(U)$ 的系数是 $e^{-tE_\lambda}\dim V_\lambda$。一般的类核不直接给每项多乘维数，这里来自第二个变量取单位元。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解。** 若 $\lambda$ 非零且所有坐标等于 $q$，则 $E_\lambda=nq^2\ge n$，$q=\pm1$ 取等。否则存在 $k$ 使 $\lambda_k-\lambda_{k+1}\ge1$。任何 $i\le k<j$ 都对（21.2）的成对和至少贡献一，故该和至少 $k(n-k)\ge n-1$；平方和至少为一。因此非零频率的衰减率均至少为 $n$，包括 $n=1$ 的常列情形。零均值即 $\chi_0$ 系数为零，余项的平方模逐个乘 $e^{-2tE_\lambda}$。Parseval 得算子范数不超过 $e^{-tn}$，在特征标 $\lambda=(1,\ldots,1)$ 上达到。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解。** 分子行列式两项共带有 $e^{ima}$，取差后为 $2i e^{ima}\sin((m+1)b)$；分母是 $2i\sin b$。$a$ 方向算子 $\tfrac12\partial_a^2$ 的衰减率为 $m^2/2$。对 $b$ 方向，设 $g(b)=\sin((m+1)b)/\sin b$，则
$$
\left(\tfrac12\partial_b^2+\cot b\,\partial_b\right)g
=\frac{(\sin b\,g)''+\sin b\,g}{2\sin b}
=-\frac{(m+1)^2-1}{2}g .
$$
因此总衰减率为 $m^2/2+\big((m+1)^2-1\big)/2=m(m+1)$，也等于 $|(m+1/2,-1/2)|^2-|(1/2,-1/2)|^2$。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

取平面的标准正交基 $u,v$ 和轴上的单位向量 $a$。基 $u\wedge a,v\wedge a$ 上，$t^{-1}$ 固定 $a$ 而在原平面按 $-\theta$ 旋转，故所求矩阵是
$$
 R(-\theta)-I=
  \begin{pmatrix}\cos\theta-1&\sin\theta\\
                 -\sin\theta&\cos\theta-1\end{pmatrix}.
$$
其行列式为 $(\cos\theta-1)^2+\sin^2\theta=2(1-\cos\theta)$，即单位圆上该角与零角之间的弦长平方。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

$\mathfrak{so}(5)$ 的实维数为 $\binom52=10$，其中两个平面各自的面积元给 $\mathfrak t$ 的二维。两个平面的交叉楔积给四个实维数，每个平面与固定轴又各给两个；所以 Jacobian 的共轭方向共八维。两角余弦为 $0,1/2$，配对因子由 (22.5) 为 $4(0-1/2)^2=1$；轴因子为 $2(1-0)=2$ 与 $2(1-1/2)=1$。总乘积为 $2$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

全部代表是 $(s\alpha,t\beta)$ 和 $(t\beta,s\alpha)$，其中 $s,t$ 各自取 $\pm1$，共有八个。每一组翻转都能补偿固定轴的定向，与原矩阵保向共轭。没有其它代表，因为一般位置时实旋转平面由共轭特征值对唯一给出。若两组 $Q_1,Q_2$ 把同一个 $t$ 都送到 $g$，则 $Q_2^{-1}Q_1$ 与 $t$ 交换。其中心化子是 $T$，因此 $Q_1 T=Q_2 T$，不是两个不同的商坐标。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

由密度直接积分，
$$
 \Pr(\varphi>\pi/2)=\frac1\pi[\varphi-\sin\varphi]_{\pi/2}^\pi
                  =\frac12+\frac1\pi.
$$
若 $x=\cos\varphi$，迹为 $1+2x$。把带权平均写为按 $[0,\pi]$ 均匀角平均 $(1+2x)^2(1-x)=1+3x-4x^3$。两个奇次项的平均因角关于 $\pi/2$ 对称而为零，故迹平方的平均恰是 $1$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

$m=2$ 时 (22.6) 相对于独立余弦的乘积测度，密度为 $2(X-Y)^2(1-X)(1-Y)$。展开括号。$\mathbb E(X-Y)^2=1$，乘 $-X-Y$ 的部分为总奇次数而期望为零，乘 $XY$ 的部分是
$$
 \mathbb E[X^3Y+XY^3-2X^2Y^2]=-2(1/2)^2=-1/2 .
$$
所以质量为 $2(1-1/2)=1$。两个余弦的独立性只用于参考测度，乘上该密度后的联合分布并不独立。

</div>

[返回第二十二章习题](22_odd_special_orthogonal_weyl_density.md#习题)

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

两个矩阵的指标分别是 $4\sin a\sin b=\sqrt6$ 与 $-4\sin a\sin b=-\sqrt6$。两值的不同已足以证明它们不是保向共轭。第一矩阵的同类角对为 $(a,b),(b,a),(-a,-b),(-b,-a)$。这是两个平面顺序乘上两种偶变号选择；只把一个角变号的代表属于另一个类。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

记 $X,Y$ 为两个独立的均匀角余弦。$\operatorname{tr}g=2(X+Y)$，根据 (23.5) 要在参考乘积测度下平均
$$
 4(X+Y)^2(X-Y)^2=4(X^4+Y^4-2X^2Y^2).
$$
均匀角下 $\mathbb EX^2=1/2$，由 $\cos^4\theta=(3+4\cos2\theta+\cos4\theta)/8$ 有 $\mathbb EX^4=3/8$。利用独立性，答案为 $4(2\cdot3/8-2(1/2)^2)=1$。一次或奇次余弦矩从来没有进入这个积。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

选 $\det S=-1$ 的正交 $S$，令 $g'=SgS^\mathsf T$。这是 $G$ 上的群自同构，故推前的 Haar 概率测度仍是自身。共轭保持完整的多重特征值，因而 $F$ 不变；而 $g'-(g')^\mathsf T=S(g-g^\mathsf T)S^\mathsf T$，由 (23.2) 知 Pfaffian 变号。函数有界可积，换元后积分等于自己的负数，必为零。这里没有把矩阵取负，也没有要求 $F$ 对取负或对转置有何对称性。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

从 (22.6) 除以 (23.5)，共同的 Vandermonde 平方与反平方根因子相消。在共同密度不为零的地方，常数比为 $2^{m(m-1)-(m-1)^2}=2^{m-1}$，余下 $\prod_p(1-x_p)$，所以
$$
 \mathbb E_{\mathrm B}[F]
 =2^{m-1}\,\mathbb E_{\mathrm D}\Bigl[F\prod_{p=1}^m(1-x_p)\Bigr].
$$
两密度在对角重合的点都为零，是 Lebesgue 零测集，不影响此式。取 $F=1$ 就得到 $\mathbb E_{\mathrm D}\prod_p(1-x_p)=2^{1-m}$。如果误把两个旋转群的重数设为相同，连常数函数都不能归一。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

在 $\mathrm{SO}(2)$ 中，角度 $\theta$ 均匀采样于 $[0,2\pi)$，迹为 $2\cos\theta$。于是迹平方平均为 $4/(2\pi)\int_0^{2\pi}\cos^2\theta\,d\theta=2$。$\mathrm{SO}(4)$ 的计算依靠两张不同旋转平面的相互作用，密度中出现 $(X-Y)^2$；$\mathrm{SO}(2)$ 只有一张平面，不能使用这份加权，答案也相应不同。

</div>

[返回第二十三章习题](23_even_special_orthogonal_weyl_orientation_and_pfaffian.md#习题)

## 第二十四章　紧辛群的 Weyl 密度

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

交换条件要求 $U=\left(\begin{smallmatrix}a&b\\-\bar b&\bar a\end{smallmatrix}\right)$，酉条件等价于 $|a|^2+|b|^2=1$，这时行列式正好为一。反过来，任意特殊酉二阶矩阵由其一个单位列和与之正交且指定行列式的第二列唯一确定；写第一列为 $(a,-\bar b)$，此第二列必须为 $(b,\bar a)$，故同属该集合。其两个特征值互为共轭，选上半圆的那一个为 $e^{\mathrm i\theta}$，便有 $\theta\in[0,\pi]$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

$A_{12}$ 的旋转角为 $-\pi/3$，$B_{12}$ 的为 $\pi$，两个 $B$ 对角参数分别为 $2\pi/3,4\pi/3$。每个因子 $|1-e^{\mathrm i\varphi}|^2=2-2\cos\varphi$，四个值依次为 $1,4,3,3$，乘积为 $36$。另有两个对角 $A$ 方向是环面本身，不在这四个平面中。总实维数为 $2+4\cdot2=10$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

行列式 $\sin\theta_1\sin(2\theta_2)-\sin(2\theta_1)\sin\theta_2$ 等于 $2\sin\theta_1\sin\theta_2(\cos\theta_2-\cos\theta_1)$。代入 (24.3)，密度为
$$
 \frac8{\pi^2}\sin^2\theta_1\sin^2\theta_2(\cos\theta_2-\cos\theta_1)^2 .
$$
换 $x_a=\cos\theta_a$ 后为 $(8/\pi^2)(x_2-x_1)^2\sqrt{1-x_1^2}\sqrt{1-x_2^2}$。两角下行列式平方的积分为 $2!(\pi/2)^2$，由两正弦的正交性直接算得；乘原式常数 $2/\pi^2$ 为一。坐标换元保积分，因此两个密度均归一化。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

单角密度为 $(2/\pi)\sin^2\theta$，故 $x\in[-1,1]$ 的密度为 $(2/\pi)\sqrt{1-x^2}$。迹是 $2x$，均值因奇对称为零。二阶矩用 $x=\sin u$ 计算：$\int_{-1}^1x^2\sqrt{1-x^2}\,dx=\int_{-\pi/2}^{\pi/2}\sin^2u\cos^2u\,du=\pi/8$，故 $\mathbb E[(2x)^2]=(8/\pi)(\pi/8)=1$。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

对于 $(\theta,\theta)$，只有角差为零的 $A_{12}$ 平面整体不动；两个倍角以及角和 $2\theta$ 都不是 $2\pi$ 的倍数。固定 Lie 代数是原有两环面实方向加上这一个实二维平面，维数四。对于 $(0,\theta)$，角差、角和及 $2\theta$ 都非零模 $2\pi$，但第一对的 $B_{11}$ 角为零，同样多两个实方向，中心化子亦为四维。这些情况的共轭方向比一般位置少两个自由度，所以 (24.2) 的一个因子为零；其角参数本身也位于低维片上，不贡献整维体积。

</div>

## 第二十五章　紧辛群的正弦投影与迹协方差

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

$n=2$ 时，偶数且不超过四的次数才有均值负一，故依次为 $0,-1,0,-1,0,0$。方差依式 (25.4) 为 $1,2,2,3,4,4$。在 $m\ge5=2n+1$ 后，两项都计满 $n$：对每个 $1\le r\le n$，$r+m$ 和 $m-r$ 均在低频投影之外，且为不同频率，各贡献一个平方范数。所以饱和值为 $2n=4$，不是只数了一个频移分支的 $n$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

在 $(m,\ell)=(1,5)$ 时，唯一可能重合的基指标是 $r=2$，公共频率 $3$ 仍在投影之内，故协方差零。对 $(2,6)$，仍是 $r=2$，但公共频率为四；短指数的 $+\phi_4$ 与长指数的 $-\phi_4$ 都留下，故为负一。对 $(3,7)$ 同理，公共频率五，也为负一。对 $(2,5)$，两指数差为三，要求 $r=3/2$，没有这样的整数基指标，因此无重合，协方差为零。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

设 $\theta$ 密度为 $(1-\cos2\theta)/\pi$。对正整数 $k$，余弦正交给 $\mathbb E\cos(k\theta)=-1/2$ 若 $k=2$，其余为零。故 $T_1,T_3$ 均值为零，$T_2$ 均值为负一。$T_m^2=2+2\cos(2m\theta)$，故 $T_1$ 的二阶矩一、方差一，$T_2$ 的二阶矩二、方差也是一。$T_1 T_3=2\cos(2\theta)+2\cos(4\theta)$，期望为负一；因两个均值均零，协方差正是负一。这里没有调用投影公式。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

固定 $r$ 时 $\sin^2(rx)=r^2x^2+O(r^4x^4)$。对有限个 $r$ 求和，得到 $K_n(x,x)=(2/\pi)\sum_{r=1}^n r^2 x^2+O_n(x^4)$。由 $\sum r^2=n(n+1)(2n+1)/6$，再对 $[0,\epsilon]$ 积分，结论为
$$
 \mathbb E N_\epsilon=\frac{n(n+1)(2n+1)}{9\pi}\epsilon^3+O_n(\epsilon^5).
$$
线性项为零来自两倍角端点的共同正弦零点。此误差常数依赖 $n$，所以不能不加控制地同时让 $n\to\infty$。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

每个 $\sin^2(rx)$ 关于 $x=\pi/2$ 对称，且归一化的 $\phi_r$ 范数平方为一，所以 $K_n$ 在前半区间的积分为 $n/2$。令 $C_{rs}=\int_0^{\pi/2}\phi_r(x)\phi_s(x)\,dx$；用 (25.2) 对指示函数，因其平方是自己，方差等于 $\operatorname{tr}C-\operatorname{tr}C^2$。在 $n=2$，两对角项为 $1/2$，非对角项由积化和差积分为
$$
 C_{12}=\frac1\pi\int_0^{\pi/2}(\cos x-\cos 3x)\,dx=\frac4{3\pi}.
$$
于是 $\operatorname{tr}C=1$，$\operatorname{tr}C^2=1/2+32/(9\pi^2)$，方差为 $1/2-32/(9\pi^2)$。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**练习 26.1 的解答。** 写 $\pi(x,y)=(e^{\mathrm i x},e^{\mathrm i y})$。覆盖李群是加法群 $\mathbb R^2$，核为 $2\pi\mathbb Z^2$。从 $\mathbb R^2$ 到环面的同态 $u\mapsto\pi(Au)$ 具有微分 $A$，故由定理 26.2 它是对应的唯一积分。它消去核，当且仅当 $A\mathbb Z^2\subseteq\mathbb Z^2$，也就是 $A$ 的每一列都为整数列。定理 26.5 给出所需的充要条件。

对给定的矩阵，所得同态为 $(z,w)\mapsto (z^2w,zw^2)$。核元素满足 $z^2w=zw^2=1$，两式相除得 $z=w$，再得到 $z^3=1$；每个满足这两条件的点都在核中。因此核恰为 $\{(z,z):z^3=1\}$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**练习 26.2 的解答。** 因为源李代数是一维交换李代数，$u\mapsto uC$ 保持李括号。沿 $\pi(t)=e^{\mathrm i t}$ 取普遍覆盖后，由第三章命题 3.6 或定理 26.2，唯一的积分是 $t\mapsto e^{tC}$。覆盖核由 $2\pi$ 生成，故它能下降恰当 $e^{2\pi C}=I_2$。

对第一个矩阵，有 $C^2=-4I_2$。分开矩阵指数的奇偶项得 $e^{tC}=\cos(2t)I_2+\tfrac12\sin(2t)C$。取 $t=2\pi$ 得 $I_2$，所以能下降。对第二个矩阵，有 $C^2=0$、$C\ne0$，从而 $e^{2\pi C}=I_2+2\pi C\ne I_2$，所以无法下降。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**练习 26.3 的解答。** 把 $\mathrm{GL}(\mathrm{Sym}^n\mathbb C^2)$ 看成实李群。给定李代数同态向普遍覆盖 $\mathrm{SU}(2)$ 提升后，其微分为 $D\rho_n\circ(D\rho)^{-1}\circ D\rho=D\rho_n$，故在覆盖上的积分就是 $\rho_n$。中央元 $-1$ 在 $\mathbb C^2$ 上作用为 $-I$，在 $n$ 重张量积上因每个因子各贡献一个负号而作用为 $(-1)^n I$，在对称幂上仍然如此。因此 $\rho_n$ 消去双覆盖核 $\{1,-1\}$ 当且仅当 $n$ 为偶数。用定理 26.5 即得结论。$n=0$ 给一维平凡表示而可下降，$n=1$ 给标准二维表示，$-1$ 的作用为 $-I$ 而无法下降。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**练习 26.4 的解答。** 由于 $\widetilde G$ 单连通，$f\circ\pi_G$ 有唯一的保单位元提升 $\tilde f$ 到 $\widetilde H$。在每点附近用 $\pi_H$ 的光滑局部逆表示该提升可知它光滑。映射 $(x,y)\mapsto\tilde f(xy)$ 和 $(x,y)\mapsto\tilde f(x)\tilde f(y)$ 都是 $(x,y)\mapsto f(\pi_G(x)\pi_G(y))$ 的提升，并在单位元对上相同。定义域连通，故二者相同，证明提升保持群乘法。对提升等式求导得
$$
D\tilde f=(D\pi_H)^{-1}\circ Df\circ D\pi_G.
$$
圆周例中，$e^{\mathrm i(mt)}=(e^{\mathrm i t})^m$，所以 $\tilde f(t)=mt$，它把 $2\pi k$ 送到 $2\pi mk$（$k\in\mathbb Z$）。公式也适用于 $m=0$ 和 $m<0$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**练习 26.5 的解答。** 令 $\widetilde\ell=(D\pi_H)^{-1}\ell D\pi_G$。它和 $\widetilde\ell^{-1}$ 可分别积分为 $\widetilde F$ 和 $\widetilde E$。两方向的复合在各自的单位元处微分为恒等，由定理 26.2 的唯一性都为恒等映射。因此 $\widetilde F$ 是同构而 $\widetilde E=\widetilde F^{-1}$。

记 $K_G=\ker\pi_G$、$K_H=\ker\pi_H$。若 $\widetilde F(K_G)=K_H$，则 $\pi_H\widetilde F$ 消去 $K_G$，而 $\pi_G\widetilde E$ 消去 $K_H$。定理 6.12 给出分别下降后的 $F:G\to H$ 和 $E:H\to G$，由覆盖投影满射可知 $FE$、$EF$ 都是相应的恒等映射。对 $F\pi_G=\pi_H\widetilde F$ 求导，得到 $DF=\ell$。

反过来，若 $F:G\to H$ 是微分为 $\ell$ 的李群同构，按练习 26.4，它的提升的微分是 $\widetilde\ell$，故这个提升就是 $\widetilde F$。从 $\pi_H\widetilde F=F\pi_G$ 得 $\widetilde F(K_G)\subseteq K_H$。若 $y\in K_H$，取 $\widetilde F(x)=y$，则 $F(\pi_G(x))=\pi_H(y)=e_H$。由 $F$ 单射，$\pi_G(x)=e_G$，即 $x\in K_G$。所以两核确实按 $\widetilde F$ 对应。

</div>

<div data-mb-solution="ch26-ex06-answer" data-mb-for="ch26-ex06">

**练习 26.6 的解答。** 加法群 $\mathbb R^2$ 是该交换李代数的一个单连通实现，由定理 26.8 它给出单连通模型。根据定理 26.9，有 $G\simeq\mathbb R^2/\Gamma$，其中 $\Gamma$ 是离散闭子群。

若 $\Gamma=\{0\}$，商是 $\mathbb R^2$。否则，因闭离散子集在紧球中只有有限多个点，可取一个最短非零向量 $v\in\Gamma$。将与 $v$ 平行的群元素减去适当的整数倍 $v$，余项的长度小于 $\|v\|$，所以余项只能为零。于是 $\Gamma\cap\mathbb Rv=\mathbb Zv$。如果 $\Gamma$ 只张成一条直线，取 $v$ 为一条坐标轴的基向量，便得商 $S^1\times\mathbb R$。

如果 $\Gamma$ 张成整个平面，把它正交投影到 $v^\perp$。给每个格点减一个整数倍 $v$，可使其沿 $v$ 的分量长度小于 $\|v\|$。因此有界的投影集合只能来自有界区域内的有限多个原像代表，投影子群仍闭且离散。它非零，在这条直线上用前面同样的取余方法，以最短非零向量为生成元，取格点 $w$ 提升这个生成元。任一格点减去某个整数倍的 $w$ 后投影为零，因此它是 $v,w$ 的整数线性组合。用这两个向量作线性坐标，商即 $S^1\times S^1$。

任一 $\mathbb R^{2-r}\times(S^1)^r$ 中的紧子群向加法向量空间投影必为零，因为非零向量的整数倍无界。因此这个群的最大紧子群恰是 $\{0\}\times(S^1)^r$。李群同构保持该子群的维数 $r$，所以三种实现互不同构。

</div>

<div data-mb-solution="ch26-ex07-answer" data-mb-for="ch26-ex07">

**练习 26.7 的解答。** 乘法是
$$
P(x,y,z)P(u,v,w)=P(x+u,y+v,z+w+xv).
$$
交换两因子只把第三坐标里的 $xv$ 换成 $uy$。故中心条件恰是 $xv=uy$ 对所有 $u,v$ 成立，分别取 $(u,v)=(0,1),(1,0)$ 得 $x=y=0$。反过来，$x=y=0$ 满足该条件，所以中心为 $\{P(0,0,z):z\in\mathbb R\}$。

矩阵条目 $(x,y,z)$ 给出 $N$ 与 $\mathbb R^3$ 的微分同胚，故 $N$ 单连通。中心与加法群 $\mathbb R$ 同构。非平凡的离散闭子群在每个有界闭区间只含有限个点，所以存在最小正元素 $a$。给其任一元素减去适当的整数倍 $a$，余项在 $[0,a)$ 内，故只能为零。于是定理 26.9 说明连通实现都是 $N$ 或 $N/\Gamma_a$，其中 $\Gamma_a=\{P(0,0,ma):m\in\mathbb Z\}$。对 $a,b>0$，令 $c=b/a$，定义 $A(P(x,y,z))=P(cx,y,cz)$。由于 $c(xv)=(cx)v$，上述乘法公式给 $A$ 是群同态，且反向比例 $1/c$ 给光滑逆。$A$ 将 $\Gamma_a$ 送到 $\Gamma_b$，所以这些非平凡商全部同构。它们与 $N$ 不同构，因为 $N\to N/\Gamma_a$ 是连通覆盖且有非平凡核，按引理 26.1，目标不可能单连通。

</div>

<div data-mb-solution="ch26-ex08-answer" data-mb-for="ch26-ex08">

**练习 26.8 的解答。** 加法群 $\mathbb R$ 的李群自同构恰为 $A:\mathbb R\to\mathbb R$、$A(t)=ct$，其中 $c$ 是非零实数。事实上，该线性同态给出微分 $c$，而定理 26.2 说明相同微分只对应一个同态。按定理 26.9，$G_a\to G_b$ 的同构来自某个这样的自同构，它必须把 $a\mathbb Z$ 送到 $b\mathbb Z$。这等价于 $|c|a=b$，因为两者的最小正元素分别为 $|c|a$ 和 $b$。

反过来，$c=b/a$ 和 $c=-b/a$ 都满足子群条件，因而都给出商群同构。用 $Dq_a,Dq_b$ 识别两侧李代数，对降下的等式 $Fq_a=q_b A$ 求导，得到微分恰为标量 $c$。所以可能的微分为 $\pm b/a$，其中含 $1$ 当且仅当 $a=b$。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**练习 27.1 的解答。** 取 $U=\{g\in O(2):\det g=-1\}$。行列式连续且在 $O(2)$ 上只取 $\pm1$，故 $U$ 非空且既开又闭。行列式在共轭下不变，而 $T$ 上行列式恒为 $1$，故 $U$ 不与 $T$ 中任何共轭类相交。任取一个反射矩阵，左平移把 $T$ 送到 $U$，两者等 Haar 测度且合起来是全群。所以 $1_U$ 是连续类函数，在全群的归一化积分为 $1/2$，在 $T$ 上却恒为零，任何仅以它在 $T$ 上的值为输入的环面积分都无法区分它与零函数。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**练习 27.2 的解答。** 选 $\theta\notin\pi\mathbb Z$，则 $t(\theta)$ 有两个不同特征值，故与它交换的酉矩阵必须分别保持两个坐标轴。在 $\mathrm{SU}(2)$ 中这样的矩阵恰为 $T$，所以 $T$ 是最大环面。任一正规化元素把两条坐标轴保持或交换。逐一保持的矩阵在 $T$ 内，交换两轴的可用 $\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ 代表其陪集。因此 $W$ 有两个元素，非单位元把 $\theta$ 送到 $-\theta$。

在商 $\mathfrak{su}(2)/\mathfrak t$ 中，可用形如 $\left(\begin{smallmatrix}0&u\\-\bar u&0\end{smallmatrix}\right)$ 的实二维方向作代表。它给出与不变内积下正交补相同的行列式，因为两种空间都与该商线性同构并与环面共轭相容。$\operatorname{Ad}_{t(\theta)^{-1}}$ 将 $u$ 乘上 $e^{-2\mathrm i\theta}$，故 $J(t(\theta))=|1-e^{-2\mathrm i\theta}|^2=4\sin^2\theta$。于是
$$
\int_{\mathrm{SU}(2)}|\operatorname{tr}g|^2\,d\mu_G(g)
=\frac12\int_0^{2\pi} (4\cos^2\theta)(4\sin^2\theta)\,\frac{d\theta}{2\pi}
=1 .
$$
最后一步用 $\cos^2\theta\sin^2\theta=\tfrac14\sin^2(2\theta)$，而一周期上的 $\sin^2$ 平均为 $1/2$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**练习 27.3 的解答。** $t$ 的三个特征值是单位圆上的三次单位根。任意两根的夹角的余弦都是 $-1/2$，故弦长的平方为 $2-2(-1/2)=3$。三对相乘得 $J(t)=27$。

与 $s$ 交换的矩阵保持特征值 $1$ 的二维复平面与特征值 $z$ 的复直线，反过来保持这两个正交特征空间的酉矩阵都与 $s$ 交换。因此中心化子为 $U(2)\times U(1)$ 的分块副本，实维数是 $4+1=5$，大于对角环面的维数 $3$。所以 $s$ 奇异。取 $g_u=\operatorname{diag}(R(u),1)$，其中 $R(u)$ 是前两坐标上的实平面旋转，$0<u<\pi/4$。它与 $s$ 交换，故每个 $(g_uT,s)$ 都在 $\Psi^{-1}(s)$。若 $g_uT=g_vT$，则 $R(v-u)$ 是对角矩阵，这迫使 $v-u=0$，因为它的绝对值小于 $\pi/4$。于是这些原像彼此不同。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**练习 27.4 的解答。** $T_1\times T_2$ 是紧连通交换子群。若一个环面包含它，把该环面分别投影到 $G_i$，得到含 $T_i$ 的紧连通交换子群。投影像紧而闭，故是嵌入李子群；因 $T_i$ 极大，投影像只能是 $T_i$。这证明 $T_1\times T_2$ 已经极大。

正规化直积环面等价于每个分量正规化相应环面，所以正规化子是 $N_{G_1}(T_1)\times N_{G_2}(T_2)$，得 Weyl 群 $W_1\times W_2$。用各因子不变内积的正交直和，环面李代数的正交补为 $\mathfrak m_1\oplus\mathfrak m_2$，且 $\operatorname{Ad}_{(t_1,t_2)^{-1}}$ 分别作用在两个分量。行列式按块相乘，得 $J(t_1,t_2)=J_1(t_1)J_2(t_2)$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**练习 27.5 的解答。** 由第七章的四元数模型，$t(\theta)=\operatorname{diag}(e^{\mathrm i\theta},e^{-\mathrm i\theta})$ 的像是绕一根固定轴转过 $2\theta$ 的旋转，故 $T'$ 是该轴的旋转环面，也是最大环面。因为 $\rho|_T$ 满射到 $T'$ 且 $\ker\rho=\{\pm I\}\subseteq T$，有 $\rho^{-1}(T')=T$。若 $g$ 正规化 $T$，则 $\rho(g)$ 正规化 $T'$。反过来，若 $\rho(g)$ 正规化 $T'$，对 $T'=\rho(T)$ 的共轭取原像，便得 $gTg^{-1}=T$。由于 $\rho$ 满射，正规化子诱导的商同态满射；若一个 $g$ 的像落入 $T'$，则 $g\in T$，故商同态也单射。

对等式 $\rho\circ c_t=c_{\rho(t)}\circ\rho$ 求微分，得 $D\rho$ 交织两边的伴随作用。它把 $\operatorname{Lie}(T)$ 同构到 $\operatorname{Lie}(T')$，因而两边作用在各自环面李代数的商向量空间上的行列式相同。该商可用不变内积的正交补计算，所以 $J_{\mathrm{SO}(3)}(\rho(t(\theta)))=J_{\mathrm{SU}(2)}(t(\theta))=4\sin^2\theta$。若 $\phi$ 是 $\mathrm{SO}(3)$ 的旋转角，这个因子写作 $4\sin^2(\phi/2)$。最后，映射 $\phi=2\theta\bmod 2\pi$ 把归一化角度测度 $d\theta/(2\pi)$ 送到 $d\phi/(2\pi)$。把 $\theta$ 的区间分成两个长度为 $\pi$ 的半周，分别换元后每段贡献目标测度的一半，故两边的加权环面测度正按此覆盖相容。

</div>
