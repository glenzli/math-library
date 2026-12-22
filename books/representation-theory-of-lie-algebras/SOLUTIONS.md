# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由命题 1.2，
$$
[h,e]=2abE,\qquad [h,f]=-2acF,\qquad [e,f]=bcH.
$$
因为 $H,E,F$ 都非零，命题 1.5 的三个条件分别等价于
$$
(a-1)b=0,\qquad (a-1)c=0,\qquad bc=a.
$$
若 $a=1$，则必须且只须 $bc=1$，所以 $b\ne0$，$c=b^{-1}$。若 $a\ne1$，则前两式给出 $b=c=0$，第三式再给出 $a=0$。因此全部参数是 $(0,0,0)$ 与 $(1,b,b^{-1})$（$b\in\mathbb C\setminus\{0\}$）。

对于后一类，取
$$
D=\begin{pmatrix}b&0\\0&1\end{pmatrix}.
$$
直接相乘可得 $DHD^{-1}=H$、$DED^{-1}=bE$、$DFD^{-1}=b^{-1}F$，所以三个算子由标准表示同时换基得到。对于 $(0,0,0)$，若 $DHD^{-1}=0$，左右分别乘 $D^{-1}$ 和 $D$ 就会得到 $H=0$，与 $H$ 的定义矛盾。因此平凡作用不是标准表示换基所得。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 设 $W$ 是伴随表示的非零子模，取 $0\ne Y=aE+bH+cF\in W$。由例题 1.11 的伴随作用表，
$$
eY=-2bE+cH,\qquad e^2Y=-2cE.
$$
若 $c\ne0$，则 $e^2Y$ 是 $W$ 中 $E$ 的非零倍数；若 $c=0$ 而 $b\ne0$，则 $eY$ 是这样的向量；若 $b=c=0$，则 $Y$ 本身就是。三种情形都得到 $E\in W$。

同一张表给出 $f(E)=-H$、$f(H)=2F$。由 $W$ 对 $f$ 不变，先得到 $H\in W$，再得到 $F\in W$。命题 1.2 说明 $E,H,F$ 张成整个 $\mathfrak g$，故 $W=\mathfrak g$。伴随表示空间非零，按定义 1.7，它不可约。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 三个给定算子都是复线性的。对任意 $(a,b)\in M$，按先右后左的次序计算，
$$
\begin{aligned}
(he-eh)(a,b)&=(b,0)-(-b,0)=(2b,0),\\
(hf-fh)(a,b)&=(0,-a)-(0,a)=(0,-2a),\\
(ef-fe)(a,b)&=(a,0)-(0,b)=(a,-b).
\end{aligned}
$$
这分别是 $2e(a,b)$、$-2f(a,b)$、$h(a,b)$。由命题 1.5，这三个算子给出表示。

设 $W$ 是一个子模。对任意 $(a,b)\in W$，由 $W$ 对 $h$ 不变，
$$
(a,0)=\tfrac12\bigl((a,b)+h(a,b)\bigr)\in W,\qquad
(0,b)=\tfrac12\bigl((a,b)-h(a,b)\bigr)\in W.
$$
令 $S=\{s\in\mathbb C^2:(s,0)\in W\}$，这是一个线性子空间。若 $(s,0)\in W$，施行 $f$ 得 $(0,s)\in W$；若 $(0,s)\in W$，施行 $e$ 又得 $(s,0)\in W$。因此两个分量允许出现的系数向量恰好来自同一个 $S$。刚才的拆分表明 $W\subseteq S\oplus S$；反过来，若 $a,b\in S$，则 $(a,0),(0,b)\in W$，所以 $(a,b)\in W$。故 $W=S\oplus S$，而且 $S$ 由 $W$ 唯一确定。

反过来，任取线性子空间 $S\subseteq\mathbb C^2$，三个给定算子都把 $S\oplus S$ 送回自身。由第 1.3 节对 $\mathfrak g$ 的子模检验，它就是一个子模。因此全部子模是这些 $S\oplus S$，维数为 $2\dim S$，可能取值是 $0,2,4$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 记 $p_k=x^{3-k}y^k$（$0\le k\le3$）。偏导每次降低一次次数，再乘 $x$ 或 $y$ 补回一次，因此三个算子都保持 $P_3$。具体地，
$$
hp_k=(3-2k)p_k,\qquad ep_k=kp_{k-1},\qquad fp_k=(3-k)p_{k+1},
$$
其中约定 $p_{-1}=p_4=0$；这两处对应的是对不含相应变量的单项式求偏导。

对 $1\le k\le3$，$ep_k$ 所在基向量的 $h$-特征值比 $p_k$ 的大 $2$，所以 $(he-eh)p_k=2kp_{k-1}=2ep_k$。在 $k=0$ 时，两边同为零。对 $0\le k\le2$，$fp_k$ 所在基向量的 $h$-特征值比 $p_k$ 的小 $2$，所以 $(hf-fh)p_k=-2(3-k)p_{k+1}=-2fp_k$。在 $k=3$ 时，两边同为零。最后，对所有 $0\le k\le 3$，
$$
(ef-fe)p_k
=\bigl((3-k)(k+1)-k(4-k)\bigr)p_k
=(3-2k)p_k=hp_k.
$$
在 $k=3$ 时第一项为零，在 $k=0$ 时第二项为零，故这条计算也覆盖两个端点。等式在一组基上成立，所以是算子等式。由命题 1.5，所给算子构成表示。

由 $hp_k=(3-2k)p_k$，在这组基上比较特征向量方程的系数，可知权恰为 $3,1,-1,-3$，并且对 $0\le k\le3$，权 $3-2k$ 的权空间为 $\mathbb C p_k$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 由命题 1.10 逐次施行 $f$，对每个整数 $k\ge0$ 都有
$$
hv_k=(\lambda-2k)v_k.
$$
即使某个 $v_k=0$，这个等式也成立。由命题 1.5，有 $ef=fe+h$，因而
$$
ev_1=(fe+h)v_0=\lambda v_0,
$$
这就是 $k=1$ 的公式。若公式对某个 $k\ge1$ 成立，那么
$$
\begin{aligned}
ev_{k+1}
&=(fe+h)v_k\\
&=k(\lambda-k+1)v_k+(\lambda-2k)v_k\\
&=(k+1)(\lambda-k)v_k.
\end{aligned}
$$
归纳得到所求公式。

命题 1.13 适用于非零权向量 $v$，所以 $f^{\dim V}v=0$。由于 $v_0=v\ne0$，确实存在最大的非零指标 $m$。在公式中取 $k=m+1$，得到
$$
0=ev_{m+1}=(m+1)(\lambda-m)v_m.
$$
复数域中 $m+1\ne0$，又有 $v_m\ne0$，所以 $\lambda=m$。

从 $v_0$ 到 $v_m$ 的每个向量都非零，否则从某一步得到零，以后各步也都只能得到零。这些向量的 $h$-特征值是 $\lambda,\lambda-2,\ldots,\lambda-2m$，两两不同。由命题 1.13 证明中所用的线性代数结论，它们线性无关。它们张成的子空间对 $h$ 不变；$f$ 把每个 $v_k$ 送到下一项，把 $v_m$ 送到零；$e$ 把每个 $v_k$（$k\ge1$）送到上一项的倍数，把 $v_0$ 送到零。由第 1.3 节的子模检验，这就是一个 $m+1$ 维子模。特别地，若 $m=0$，则 $\lambda=0$，所得是一条带平凡作用的直线。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 命题 2.3 给出
$$
ev_0=0,\quad ev_1=3v_0,\quad ev_2=4v_1,\quad ev_3=3v_2.
$$
降算子将 $v_0,v_1,v_2$ 分别送到下一项，并将 $v_3$ 送到零。因此按列记录基向量的像，
$$
[e]=\begin{pmatrix}0&3&0&0\\0&0&4&0\\0&0&0&3\\0&0&0&0\end{pmatrix},\qquad
[f]=\begin{pmatrix}0&0&0&0\\1&0&0&0\\0&1&0&0\\0&0&1&0\end{pmatrix}.
$$
先降两次得到 $f^2v_0=v_2$，再升两次得到 $e^2v_2=4\cdot3\,v_0=12v_0$。相反，先升时第一步 $ev_0$ 就为零，所以 $f^2e^2v_0=0$。最高向量只能先往降低权的方向走，交换两次操作的次序改变了结果。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 每施行 $f=y\partial_x$ 一次，便从 $x$ 的指数取出一个因子，并将一个 $x$ 换成 $y$。归纳得到
$$
f^jx^m=\frac{m!}{(m-j)!}x^{m-j}y^j\quad(0\le j\le m),
$$
而 $j>m$ 时导数链已为零。故由单项式基 $p_j=x^{m-j}y^j$ 到降链基，只需各乘非零的因子 $m!/(m-j)!$。

设 $U$ 是非零子模，选其中的 $P=\sum_j a_j p_j\ne0$。令 $r$ 为最大的 $a_r\ne0$ 的下标。由于 $e=x\partial_y$，对 $j<r$ 的项施行 $e^r$ 会得到零，而最后一项的结果是 $r!a_r x^m$，非零。于是 $x^m\in U$；再施行 $f^j$，由刚才的公式可得到所有 $p_j$ 的非零倍数。因此 $U=P_m$，证明不可约。$m=0$ 时也一样，$r=0$，且仅有常数基向量。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 取 $0\ne v\in V_3$。由于 $eV_3\subseteq V_5=0$，它是权为 $3$ 的最高向量。由定理 2.4，$v,fv,f^2v,f^3v$ 张成一个四维子模 $W\simeq V_3$，其中 $h$ 的权为 $3,1,-1,-3$。

商 $V/W$ 是一维表示，作用算子是标量，交换子均为零。于是 $[e,f]=h$ 迫使 $h=0$，再由 $[h,e]=2e$、$[h,f]=-2f$ 得 $e=f=0$，所以商模平凡。取 $W$ 的一组基，补上商模基向量的任一原像；$h$ 的矩阵是分块上三角，两个对角块分别是 $h|_W$ 和商模上的零算子。故特征多项式是
$$
t(t-3)(t-1)(t+1)(t+3).
$$
这些结论只用了子模、商模和一个最高权链，没用完全可约性。甚至可以从五个不同的根得知这个例子里的 $h$ 可对角化；但一般的模直和结论不能只靠这一例子的特征多项式。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 记 $v_0\in V_m$、$w_0\in V_n$ 为各自的最高向量。若 $A$ 与 $e$ 交换，则 $eAv_0=Aev_0=0$，而 $\ker(e|_{V_n})=\mathbb Cw_0$，所以 $Av_0=cw_0$。若它也与 $h$ 交换，则 $m\,cw_0=n\,cw_0$。当 $m\ne n$ 时，$c=0$，进一步 $A f^jv_0=f^jAv_0=0$，整个 $A$ 为零。

当 $m=n$，以定义中的同一个多项式模 $V_m$ 识别两边，并取相同最高向量。$A f^jv_0=c f^jv_0$ 对整条降链成立，而链是基，所以 $A=cI$。任何标量乘恒等反过来当然与三个算子交换。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 命题 2.8 说明 $\Omega$ 在 $V_2$ 上是 $8I$，在 $V_0$ 上是零。所以投到前者的投影为 $\Omega/8$，投到后者的投影为 $I-\Omega/8$。它们在各直和因子上分别取恒等或零，从而确是所述投影。因为 $\Omega$ 与三个作用算子都交换，这两个投影是模同态。

另一方面，$V_2$ 的中间权为 $0$，而 $V_0$ 整个空间也是权 $0$。若 $B$ 是多项式，$B(h)$ 在这两条直线上都乘同一个数 $B(0)$，不能在前一条取恒等而在后一条取零。故仅凭 $h$ 的多项式无法得到所求投影。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 三类最高权的 Casimir 标量为 $4\cdot6=24$、$2\cdot4=8$、$0$。因此分别在这三个值上取 $1$、在其余两个值上取 $0$ 的插值多项式给出
$$
\Pi_4=\frac{\Omega(\Omega-8I)}{384},\qquad
\Pi_2=\frac{\Omega(24I-\Omega)}{128},\qquad
\Pi_0=\frac{(\Omega-24I)(\Omega-8I)}{192}.
$$
代入任一因子的 Casimir 标量即可验证，这些算子分别投到所列部分。三个算子都是 $\Omega$ 的多项式，故与 $h,e,f$ 交换。两个 $V_2$ 因子上 $\Omega$ 都是 $8I$，任何多项式必在两者上乘同一个标量，不能只保留其中一个副本。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 有 $eu_1=2u_0$、$eu_2=2u_1$，另一份基也一样。取
$$
\begin{aligned}
w_4&=u_0\otimes v_0,\\
w_2&=u_0\otimes v_1-u_1\otimes v_0,\\
w_0&=u_0\otimes v_2-u_1\otimes v_1+u_2\otimes v_0.
\end{aligned}
$$
张量积中权相加，三者依次为 $4,2,0$。$ew_4=0$。对 $w_2$，两项都升为 $2u_0\otimes v_0$，带相反符号抵消。对 $w_0$，第一项升为 $2u_0\otimes v_1$，中间带负号的项升为 $-2u_0\otimes v_1-2u_1\otimes v_0$，最后一项升为 $2u_1\otimes v_0$，也抵消。三个向量非零，故分别生成 $V_4,V_2,V_0$。

这些子模都处于同一个 Casimir 算子的不同特征空间中（标量分别为 $24,8,0$），所以它们的和是直和。维数之和 $5+3+1=9$ 等于 $\dim(V_2\otimes V_2)$，因而是整个空间。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 读出非负权的重数 $d_4=1,d_3=0,d_2=2,d_1=1,d_0=3$，所有 $j>4$ 时 $d_j=0$。由推论 3.3，用同奇偶的相邻重数相减：最高权 $4,2,1,0$ 的重数分别为 $1,2-1,1-0,3-2$，均为 $1$，没有别的因子。故该模同构于
$$
V_4\oplus V_2\oplus V_1\oplus V_0.
$$
维数为 $5+3+2+1=11$，而直接把所给多项式的系数相加也得到 $11$。此处重数相减不能用 $d_j-d_{j+1}$，因为每条降链只经过与最高权同奇偶的权。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 每项 $u_i\otimes v_{r-i}$ 都有权 $m+n-2r$。升算子作用后，在权加 $2$ 的基向量 $u_i\otimes v_{r-1-i}$（$0\le i\le r-1$）上的系数，来自原和式中两个相邻的项：
$$
(r-i)(n-r+i+1)c_i+(i+1)(m-i)c_{i+1}.
$$
它们都为零是 $ew=0$ 的充要条件，因此
$$
c_{i+1}=-\frac{(r-i)(n-r+i+1)}{(i+1)(m-i)}c_i
\qquad(0\le i<r).
$$
因为 $i+1\ge1$ 且 $i\le r-1<m$（若 $r=0$ 则没有这一步），分母非零。不同的 $i$ 对应不同的基张量，故 $c_0=1$ 所得的 $w$ 非零。

对 $(m,n,r)=(2,3,2)$，递推给出 $c_1=-2,c_2=3$。所以 $w=u_0\otimes v_2-2u_1\otimes v_1+3u_2\otimes v_0$，最高权为 $2+3-4=1$，生成一个 $V_1$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 对 $X,Y\in\mathfrak g$、$\varphi\in V_m^*$ 和 $v\in V_m$，
$$
(X(Y\varphi))(v)=\varphi(YXv),\qquad
(Y(X\varphi))(v)=\varphi(XYv).
$$
相减就是 $-\varphi([X,Y]v)=([X,Y]\varphi)(v)$。作用线性，所以这确是表示。设 $\varphi_j$ 是降链基 $v_0,\ldots,v_m$ 的对偶基。因为 $e$ 在原基上永远不产生 $v_m$ 项，$e\varphi_m=0$；而 $hv_m=-mv_m$，所以 $h\varphi_m=m\varphi_m$。由定理 2.4，这个最高向量生成一个维数为 $m+1$ 的不可约模，已占满 $V_m^*$，故 $V_m^*\simeq V_m$。

定理 3.5 中的每个非平凡不可约因子都不含同时被 $h,e,f$ 消去的非零向量：若含有，该向量就张成非零的平凡子模。故题求维数等于张量积分解中 $V_0$ 的重数。$m+n-2r=0$ 且 $r\le\min(m,n)$ 恰在 $m=n$、$r=m$ 时可行，所以维数在 $m=n$ 时为 $1$，否则为 $0$。

</div>
