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
