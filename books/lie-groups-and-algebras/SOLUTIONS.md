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
