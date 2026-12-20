# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 记 $\eta(\lambda)=\lambda1_A$。这个映射是 $k$-线性的，并且 $\eta(1)=1_A$。由定义 1.1 的双线性，
$$
\eta(\lambda)\eta(\mu)
=(\lambda1_A)(\mu1_A)
=(\lambda\mu)(1_A1_A)
=(\lambda\mu)1_A
=\eta(\lambda\mu).
$$
所以按定义 1.3，$\eta$ 是同态。若 $f:k\to A$ 是任一同态，则 $f(1)=1_A$，并由 $k$-线性得到 $f(\lambda)=\lambda f(1)=\eta(\lambda)$，故它是唯一的。

若 $\dim_k A=1$，则 $A\ne\{0\}$，所以 $1_A\ne0$：否则每个 $a\in A$ 都满足 $a=1_Aa=0$。于是 $1_A$ 是 $A$ 的一组基，$\eta$ 是双射，因而是同构。若 $A$ 为零代数，$\eta$ 仍存在，它就是零映射。此时 $\eta(1)=0=1_A$，仍然符合保幺条件。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 令 $K=\{(0,b):b\in k\}$。这是一个一维子空间，且对所有 $a,b,d\in k$，
$$
(a,b)\star(0,d)=(0,ad),
\qquad
(0,d)\star(a,b)=(0,da).
$$
两种乘积都在 $K$ 中，所以 $K$ 是双边理想（定义 1.4）。

设 $J$ 是 $D$ 的双边理想。若 $J$ 含有一个 $(a,b)$，其中 $a\ne0$，则
$$
(a,b)\star(a^{-1},-a^{-2}b)=(1,0)\in J.
$$
$(1,0)$ 是 $D$ 的单位元，所以 $J=D$。若 $J$ 不含这样的元素，则 $J\subseteq K$。由于 $K$ 是一维空间，它的非零子空间只能是它本身。故全部双边理想是 $\{0\}$、$K$、$D$。

定义 $\varphi:D/K\to k$ 为 $\varphi((a,b)+K)=a$。两个陪集相等恰好等价于第一坐标相等，因此 $\varphi$ 良定义且单射。任意 $a\in k$ 都由 $(a,0)+K$ 映到，故它满射。取第一坐标保持加法和数乘，按命题 1.5，商中乘积的第一坐标是 $ac$，而商中单位元的第一坐标是 $1$。所以 $\varphi$ 是 $k$-代数同构。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 上三角矩阵对加法和数乘封闭，含有 $I_2$，并且
$$
\begin{pmatrix}a&b\\0&c\end{pmatrix}
\begin{pmatrix}u&v\\0&w\end{pmatrix}
=
\begin{pmatrix}au&av+bw\\0&cw\end{pmatrix}.
$$
所以乘积仍在 $T$ 中；双线性和结合律沿用 $M_2(k)$ 中的性质，故 $T$ 是有限维带幺结合 $k$-代数。

若 $X=\begin{pmatrix}a&b\\0&c\end{pmatrix}\in T$，则 $XE_{12}=aE_{12}$，$E_{12}X=cE_{12}$。因此子空间 $J=kE_{12}$ 满足定义 1.4 的两侧条件。由命题 1.5，可以在 $T/J$ 上用代表元计算乘法。定义
$$
\psi:T/J\longrightarrow k\times k,\qquad
\begin{pmatrix}a&b\\0&c\end{pmatrix}+J\longmapsto (a,c).
$$
两个上三角矩阵相差一个 $kE_{12}$ 中的矩阵，当且仅当它们的两个对角条目分别相同。这证明了良定义性和单射性。任意数对 $(a,c)$ 都来自对角矩阵，故 $\psi$ 满射。取对角条目是线性的，上面的乘积公式表明它保乘法，且 $I_2+J$ 映到 $(1,1)$，所以 $\psi$ 是同构。

在 $M_2(k)$ 中，引理 1.9 给出 $E_{21}E_{12}=E_{22}\notin J$。因此 $J$ 在 $M_2(k)$ 中连左理想也不是。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 假设 $f:M_n(k)\to M_m(k)$ 是带幺 $k$-代数同态。由命题 1.7，$\ker f$ 是 $M_n(k)$ 的双边理想。由于 $f(I_n)=I_m\ne0$，核不是整个 $M_n(k)$，所以定理 1.11 强迫 $\ker f=\{0\}$。此时若 $f(X)=f(Y)$，由线性性可得 $X-Y\in\ker f$，故 $X=Y$。但由引理 1.9，源空间和目标空间的维数分别为 $n^2$ 和 $m^2$。线性单射会把源空间的一组基送成目标空间中的线性无关组，而 $n^2>m^2$，矛盾。

若不要求保幺，命题 1.7 的核计算仍然适用，因为它只用到线性与保乘法。若核为零，仍有同一个维数矛盾；若核非零，则由定理 1.11，核是整个源空间，映射只能是零映射。零映射确实线性且保乘法，所以在放宽后的条件下恰有这一个映射。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 设 $W\subseteq k^{1\times2}$ 是子空间。矩阵相加或数乘时，每一行做相应的向量运算，所以 $L_W$ 是线性子空间。若 $X\in L_W$ 的两行是 $w_1,w_2$，且 $B=(b_{ij})\in M_2(k)$，则 $BX$ 的第 $i$ 行是 $b_{i1}w_1+b_{i2}w_2$，仍在 $W$ 中。故 $BX\in L_W$，按定义 1.4，$L_W$ 是左理想。

反过来，设 $L$ 是 $M_2(k)$ 的左理想。记 $R(w)$ 为第一行是 $w$、第二行是零的矩阵，并定义
$$
W=\{w\in k^{1\times2}:R(w)\in L\}.
$$
因为 $w\mapsto R(w)$ 线性且 $L$ 是子空间，$W$ 也是子空间。若 $X\in L$ 的第 $j$ 行是 $w_j$，则按矩阵单位的条目（定义 1.8），$E_{1j}X=R(w_j)$。这个乘积属于 $L$，所以两行都在 $W$ 中，得到 $L\subseteq L_W$。

若 $X\in L_W$，它的两行 $w_1,w_2$ 满足 $R(w_1),R(w_2)\in L$。左乘 $E_{21}$ 把第一行移到第二行，并使第一行成为零，因而
$$
X=R(w_1)+E_{21}R(w_2)\in L.
$$
故 $L=L_W$。最后，若 $L=L_W$，则 $w\in W$ 当且仅当 $R(w)\in L$，因为 $R(w)$ 的另一行是零，总在 $W$ 中。这条判据由 $L$ 唯一确定 $W$。例题 1.13 的矩阵恰好每一行的第二坐标都为零，所以对应 $W=k(1,0)$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 作用对向量 $(x,y)$ 线性，也对 $(a,b)$ 线性，因为后者的第一坐标是线性函数。对 $(a,b),(c,d)\in A$ 和 $(x,y)\in V$，
$$
((a,b)(c,d))\cdot(x,y)=(acx,acy)=(a,b)\cdot(cx,cy).
$$
又 $(1,1)\cdot(x,y)=(x,y)$，所以满足定义 2.1。

由命题 2.5，表示是 $\rho(a,b)=a\operatorname{id}_V$。它在 $a=0$ 时为零；反过来，若它为零，用向量 $(1,0)$ 测试就得 $a=0$。故核为 $\{(0,b):b\in k\}$。若 $T:V\to V$ 是任意 $k$-线性映射，则对所有 $v\in V$ 有
$$
T((a,b)\cdot v)=T(av)=aT(v)=(a,b)\cdot T(v).
$$
所以这里每个 $k$-线性自映射都是 $A$-线性的。

这个左模不与 ${}_A A$ 同构。令 $e_2=(0,1)$。它在 $V$ 上作用为零，但在左正则模上有 $e_2\cdot e_2=e_2\ne0$。若 $S:V\to {}_A A$ 是 $A$-线性的，则 $e_2S(v)=S(e_2\cdot v)=0$ 对所有 $v$ 成立，所以 $e_2$ 不在 $S$ 的像中。这样的映射不可能是同构。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 记全体 $A$-线性映射 ${}_A A\to M$ 为 $H$。与命题 2.3 中检验线性组合的步骤一样，定义 2.2 的作用等式在逐点线性组合下保持，故 $H$ 是 $k$-向量空间。映射
$$
E:H\longrightarrow M,\qquad E(F)=F(1_A)
$$
是 $k$-线性的，因为逐点线性组合在 $1_A$ 处取值仍是相应的线性组合。

对 $m\in M$，定义 $F_m(a)=a\cdot m$。它由作用的双线性而 $k$-线性。对 $b,a\in A$，定义 2.1 给出
$$
F_m(ba)=(ba)\cdot m=b\cdot F_m(a),
$$
所以 $F_m\in H$，且 $E(F_m)=1_A\cdot m=m$。反过来，若 $F\in H$，则对任意 $a\in A$，$F(a)=F(a1_A)=a\cdot F(1_A)$。所以 $F=F_{E(F)}$，证明了 $E$ 是同构。

在列向量例中，矩阵与列向量相乘是双线性的，且满足 $(ab)v=a(bv)$、$I_2v=v$，因而可用上述结论。唯一的解是
$$
F\left(\begin{pmatrix}x&y\\ z&w\end{pmatrix}\right)
=\begin{pmatrix}x&y\\ z&w\end{pmatrix}\binom{1}{-1}
=\binom{x-y}{z-w}.
$$

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 由乘法的双线性，$L_b$ 是 $k$-线性的。若它是 $A$-线性的，则对每个 $a\in A$，定义 2.2 给出
$$
ba=L_b(a1_A)=aL_b(1_A)=ab.
$$
反过来，若 $ba=ab$ 对每个 $a$ 成立，则对任意 $a,x\in A$ 有
$$
L_b(ax)=b(ax)=(ba)x=(ab)x=a(bx)=aL_b(x).
$$
所以 $L_b$ 是 $A$-线性的。

在 $M_2(k)$ 中，设 $B=\begin{pmatrix}u&v\\w&z\end{pmatrix}$ 与所有矩阵交换。先用例题 2.11 中的矩阵单位 $E_{11}$ 测试：
$$
E_{11}B=\begin{pmatrix}u&v\\0&0\end{pmatrix},
\qquad
BE_{11}=\begin{pmatrix}u&0\\w&0\end{pmatrix}.
$$
两者相等迫使 $v=w=0$。对剩下的对角矩阵，$E_{12}B=zE_{12}$，而 $BE_{12}=uE_{12}$，故 $z=u$。反过来，每个 $uI_2$ 都与所有矩阵交换。因此所求恰为 $k$ 倍的单位矩阵。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 右乘 $e=E_{11}$ 保留第一列、清零第二列，所以 $J$ 正是第二列为零的矩阵所成的 $k$-子空间。对 $a,b\in A$，有 $a(be)=(ab)e\in J$，故矩阵左乘限制为 $A\times J\to J$。定义 2.1 的双线性、作用结合律和单位元条件都从矩阵乘法继承下来。

若 $f:J\to J$ 是 $A$-线性的，则 $f(ae)=af(e)$，所以只需确定 $f(e)$。由 $e^2=e$ 和定义 2.2，
$$
f(e)=f(e\cdot e)=ef(e).
$$
由于 $f(e)\in J$，它的第二列为零；左乘 $e$ 又清零第二行，所以这个等式迫使 $f(e)=t e$，其中 $t\in k$。因此 $f(ae)=t(ae)$。反过来，任意标量倍映射 $X\mapsto tX$ 都是 $A$-线性的，因为数乘与左乘相容。

由命题 2.10，任何到 ${}_A A$ 的 $A$-线性延拓都必须形如 $R_B$。它限制到 $J$ 后等于 $X\mapsto tX$，当且仅当 $eB=te$：必要性可在 $e$ 处取值，充分性来自 $(ae)B=a(eB)=t(ae)$。而 $eB$ 保留 $B$ 的第一行、清零第二行。因此所有延拓恰是
$$
R_B,\qquad B=\begin{pmatrix}t&0\\u&v\end{pmatrix},\qquad u,v\in k.
$$
第二行可以任取，故延拓不唯一。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 逐坐标使用左正则作用，定义 2.1 的各项条件都在两个坐标上分别成立。令 $u=(1_A,0)$、$v=(0,1_A)$。任意 $(x,y)\in M$ 都可写成 $x\cdot u+y\cdot v$。若 $F$ 是 $A$-线性的，写
$$
F(u)=(b_{11},b_{12}),\qquad F(v)=(b_{21},b_{22}).
$$
则由定义 2.2，
$$
F(x,y)=x\cdot F(u)+y\cdot F(v)
      =(xb_{11}+yb_{21},\,xb_{12}+yb_{22}).
$$
故 $F=F_B$，而 $F$ 在 $u,v$ 处的值唯一确定 $B$。反过来，每个 $F_B$ 都由乘法的双线性而 $k$-线性。对任意 $a\in A$，把 $ax,ay$ 代入公式，再用结合律把 $a$ 提到两个坐标的各项左边，得到 $F_B(ax,ay)=a\cdot F_B(x,y)$。所以每个 $F_B$ 都是 $A$-线性的。

记 $x_1=x$、$x_2=y$，设 $C=(c_{ij})$。按命题 2.3 的复合约定，先做 $F_C$ 再做 $F_B$。对 $j=1,2$，结果的第 $j$ 个坐标为
$$
\sum_{\ell=1}^2\left(\sum_{i=1}^2 x_i c_{i\ell}\right)b_{\ell j}
=\sum_{i=1}^2 x_i\left(\sum_{\ell=1}^2 c_{i\ell}b_{\ell j}\right).
$$
括号内是 $CB$ 的第 $(i,j)$ 个条目，因而 $F_BF_C=F_{CB}$。恒等映射对应对角条目为 $1_A$、其余条目为零的数组，因为代入后得到 $(x1_A,y1_A)=(x,y)$。

</div>
