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

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1　解。** 对任意 $X=\begin{pmatrix}a&b\\0&d\end{pmatrix}$，有 $XE_{12}=aE_{12}$、$E_{12}X=dE_{12}$，故 $J$ 是双边理想。又 $E_{12}^2=0$，所以 $J^2=0$。对简单模 $S$，记 $JS$ 为全部 $js$（$j\in J,s\in S$）的线性张成。因 $J$ 为左理想，$JS$ 是子模。若 $JS=S$，则 $S=JS=J(JS)=J^2S=0$，矛盾，所以 $JS=0$。

取对角线是保幺满同态 $A\to k\times k$，核为 $J$，故 $S$ 的作用因子化到 $k\times k$。设 $e=(1,0)$、$f=(0,1)$。它们是中心幂等元，$e+f=1$、$ef=fe=0$，所以 $S=eS\oplus fS$：两边是子模，每个向量都能分成这两部分，且若一个向量同时在两项中，作用 $e$ 就表明它既等于自身又等于零。简单性要求恰有一个分量非零。在那一分量上作用只是对应坐标的标量乘法，子模就是 $k$-子空间；为保持简单性，该分量必须是一维。因此恰有两个类型：
$$
k_a:\ X\cdot z=az,\qquad k_d:\ X\cdot z=dz .
$$
它们都简单，但 $E_{11}$ 在第一种上为恒等、在第二种上为零，因此不可能同构。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2　解。** 标准列模 $k^n$ 简单：若 $v$ 的第 $j$ 个坐标 $v_j$ 非零，则 $E_{ij}v=v_je_i$，子模若含 $v$ 就含所有标准基向量。现在给定任意简单 $A$ 模 $S$，取非零 $v\in S$。由 $\sum_j E_{jj}=1$，存在 $j$ 使 $v'=E_{jj}v\ne0$，于是 $E_{jj}v'=v'$。对每个 $i$ 令 $u_i=E_{ij}v'$。若 $\sum_i\lambda_i u_i=0$，左作用 $E_{jh}$ 得 $\lambda_h E_{jj}v'=\lambda_h v'=0$，因此每个 $\lambda_h=0$。故 $u_i$ 线性无关。

再由 $E_{pq}u_i=\delta_{qi}u_p$，它们的线性张成对全体矩阵单位、进而对全体矩阵封闭。这个张成是非零子模，等于 $S$。将标准基 $e_i$ 送到 $u_i$ 得到线性同构，矩阵单位在两边的作用式相同，故这个同构是 $A$-线性的。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3　解。** 题中的 $\varepsilon$ 作用满足 $\varepsilon^2=0$，故与标量作用合起来给出所述 $A$ 模。两条严格链
$$
0<ke_1<ke_1+ke_2<M,\qquad
0<ke_3<ke_3+ke_1<M
$$
都是子模链，因为它们的各项都对 $\varepsilon$ 封闭。第一条链依次以 $e_1$、$e_2$、$e_3$ 的类给出一维商，$\varepsilon$ 在第二项商中把 $e_2$ 送到已除去的 $ke_1$ 内，其余两个生成向量本就被送到零。第二条链上生成向量依次是 $e_3,e_1,e_2$ 的类，末项的 $\varepsilon e_2=e_1$ 落在前一层，也成为零。故两条都为合成列，且因子都是三份一维零 $\varepsilon$ 作用的模。

对任一简单 $A$ 模 $Q$，$\varepsilon Q$ 是子模（因为 $\varepsilon$ 与 $A$ 交换）。若非零，则 $\varepsilon Q=Q$，于是 $Q=\varepsilon Q=\varepsilon^2 Q=0$，矛盾。故 $\varepsilon$ 在简单模上必为零，进而在其任意直和上也为零。题中 $\varepsilon e_2=e_1\ne0$，所以 $M$ 不是简单模的直和。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4　解。** 任一非零真子模 $U$ 满足 $\ell_A(U)+\ell_A(M/U)=2$，且两项均为正，因此各为一。长度为一的模本身简单，故 $U$ 简单且是极大真子模。若 $U,V$ 是两个不同的非零真子模，则 $U\cap V=0$：若非零，它会等于 $U$，再由 $V$ 的简单性等于 $V$。又 $U+V$ 严格包含 $U$，故由极大性等于 $M$。所以 $M=U\oplus V$。反过来，若 $M$ 是两个简单模的内部直和，则两个直和分量本来就是不同的非零真子模。

再设两项 $U,V$ 不同构。对非零真子模 $W$，它也是简单的。将 $W$ 分别投影到 $U,V$。这两张 $A$-线性映射不可能都为零，否则 $W=0$；也不可能都非零，否则 Schur 引理使 $W$ 与 $U,V$ 都同构。故恰有一个非零而将 $W$ 同构到相应分量，另一个为零。这说明 $W$ 恰是该分量，非零真子模只有 $U,V$ 两个。这里 $U,V$ 的不同构来自合成因子清单：直和给出的二步链的因子正是这两项。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5　解。** 引理 3.1 给出 $(U+V)/V\cong U/(U\cap V)$，所以这两个商对任意简单类型 $S$ 的重数相同。记 $[X:S]$ 为 $S$ 在 $X$ 的合成因子中的出现次数。由推论 3.8，
$$
[U+V:S]=[V:S]+[(U+V)/V:S],\qquad
[U:S]=[U\cap V:S]+[U/(U\cap V):S].
$$
消去最后的商的重数，得 $[U+V:S]+[U\cap V:S]=[U:S]+[V:S]$。对所有出现过的简单类型相加即可得到长度公式；只有有限项需要相加。零子模及 $U=V$ 都由同一公式涵盖。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1　解。** 若 $M=N\oplus L$ 是子模直和，投影 $p(n+\ell)=n$ 与来自 $A$ 的作用相容，因为 $a(n+\ell)=an+a\ell$ 仍按两个分量拆开；并且 $p^2=p$、$\operatorname{im}p=N$。若反过来已知 $p$ 幂等，任意 $m$ 都等于 $p(m)+(m-p(m))$，第二项属于核。若 $x=p(y)$ 同时在核内，则 $0=p(x)=p^2(y)=p(y)=x$。所以 $M=\operatorname{im}p\oplus\ker p$ 是子模直和。

由命题 2.10，$A$ 正则左模上的自同态是 $R_b:a\mapsto ab$，且 $R_b$ 幂等当且仅当 $b^2=b$（可以在 $1$ 上检验）。写 $b=\lambda+\mu\varepsilon$，条件等价于 $\lambda^2=\lambda$、$2\lambda\mu=\mu$。域中 $\lambda=0$ 或 $1$，两种情形都给出 $\mu=0$，任何特征皆然。因此只有零映射与恒等映射满足，二者的像分别是 $0,A$，没有其他子模可以成为这种像。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2　解。** 令 $e=(1,0)$、$f=(0,I_2)$。中心性使 $eM,fM$ 都是 $A$-子模，且 $e+f=1$、$ef=fe=0$，所以 $M=eM\oplus fM$：每个 $m$ 可写成 $em+fm$，公共向量在作用 $e$ 时既被固定又被送到零。$eM$ 只受 $k$ 的标量作用，因此是 $r=\dim_k eM$ 份一维简单模 $S=k$ 的直和。$fM$ 只受 $M_2(k)$ 作用。这个因子由定理 4.6 半单，因此 $fM$ 是简单模的直和；练习 3.2 说明这些简单模都同构于 $T=k^2$。设有 $s$ 份，则 $M\cong S^r\oplus T^s$。由于 $e,f$ 在模块同构下仍作用到对应分量，$r=\dim_k eM$、$s=\dim_k fM/2$ 唯一确定。任意 $r,s\ge0$ 都由该直和实现。

于是 $\dim_k M=r+2s$，$\ell_A(M)=r+s$。两种类型的自同态代数都是 $k$：$S$ 上显然；$T$ 上用定理 4.6 证明中关于列模的右乘描述。由引理 4.5，$\operatorname{End}_A(M)\cong M_r(k)\times M_s(k)$，重数为零时省去对应因子。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3　解。** 若双边理想 $I\le M_n(\Delta)$ 含非零矩阵 $X=(x_{ij})$，取 $x_{ij}\ne0$。对任意 $p,q$，矩阵 $E_{pi} X E_{jq}$ 仅 $(p,q)$ 项可能非零，该项正是 $x_{ij}$，所以它属于 $I$。再左乘仅 $(p,p)$ 项为 $x_{ij}^{-1}$ 的矩阵，得到 $E_{pq}\in I$。特别地，单位矩阵 $\sum_p E_{pp}$ 在 $I$ 中，故 $I$ 是整个矩阵代数。

记第 $i$ 因子代数为 $B_i$，令 $e_i$ 是第 $i$ 坐标为单位、其余为零的中心幂等元。若 $J$ 是直积中的双边理想，则对 $z\in J$，每个 $e_i z$ 都在 $J$ 内，从而 $J$ 是它在各个坐标所含部分的直和：一侧由 $z=\sum_i e_i z$ 得到，另一侧由每项都在 $J$ 内得到。每一部分像在 $B_i$ 中是双边理想，因而只能是零或整个 $B_i$。反过来，选若干完整坐标、其余置零，显然在逐坐标的左右乘法下保持封闭，确为双边理想。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4　解。** 正则模上的 $A$-线性映射 $f:A\to S_i$ 由 $f(1)$ 唯一确定，因为 $f(a)=a f(1)$；反之任意 $s\in S_i$ 都给出 $a\mapsto as$，而在 $1$ 处的值为 $s$。所以取值给出 $k$-线性同构 $\operatorname{Hom}_A(A,S_i)\cong S_i$。

另一边，对正则模的直和分解分别限制该映射到各简单分量。第三章 Schur 引理保证不同类型的分量对 $S_i$ 贡献零，仅有 $m_i$ 份 $S_i$ 各贡献一份 $\operatorname{End}_A(S_i)$。因此 $d_i=m_i\delta_i$，从而
$$
m_i=\frac{d_i}{\delta_i},\qquad
\dim_k A=\sum_i m_i d_i=\sum_i\frac{d_i^2}{\delta_i}.
$$
若 $k$ 代数闭，推论 4.7 的证明适用于各自同态除代数，故 $\delta_i=1$。给定的两个类型于是分别出现 $1,3$ 次，由定理 4.6 得 $A\cong k\times M_3(k)$，维数是 $1+9=10$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5　解。** 取对角线得到 $A/J\cong k\times k$。这是两个 $1$ 阶矩阵代数的积，故半单。现在考察标准列模 $V=k^2$。直线 $ke_1$ 由上三角形状而不变。若存在子模补 $L$，它必须是一条含有 $v=xe_1+ye_2$ 且 $y\ne0$ 的直线。但 $E_{12}v=ye_1$ 是 $L$ 与 $ke_1$ 的共同非零向量，矛盾。由定理 4.3，$V$ 不半单；再由命题 4.4，$A$ 不半单。

链 $0<ke_1<V$ 有两个简单因子，分别由左上、右下坐标作用，一如练习 3.1；它们都被 $J$ 消去。但 $E_{12}$ 在整个 $V$ 上把代表商方向的 $e_2$ 送进了 $ke_1$，所产生的这个非零向量在商里不再可见。各层都被 $J$ 消去，与原模里 $J$ 仍可有非零作用并不冲突。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 理想 $(x)$ 的四次幂为零，因此 $(x)\subseteq J$。商 $A/(x)\cong k$ 是半单代数，故定理 5.5 给出反向包含。因此 $J=(x)$，且
$$
J^2=kx^2+kx^3,\qquad J^3=kx^3,\qquad J^4=0.
$$
因为 $x^3$ 在 $A$ 中非零，最小的正幂零指数为 $4$。若 $a_0=0$，$a\in J$ 幂零，不能可逆。若 $a_0\ne0$，写 $a=a_0(1+u)$，其中 $u=a_0^{-1}(a_1x+a_2x^2+a_3x^3)$，有 $u^4=0$，故
$$
a^{-1}=a_0^{-1}(1-u+u^2-u^3).
$$
乘 $a$ 验算为 $1-u^4=1$，不要求底域的特征为零。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 取 $I=0\times kE_{12}$。第二因子中严格上三角矩阵构成取对角线的核，且平方为零，故 $I$ 是平方为零的双边理想，所以 $I\subseteq J(A)$。由坐标投影可得商
$$
A/I\cong M_2(k)\times k\times k.
$$
这个商是半单代数：$M_2(k)$ 的左正则模按两列拆分为两个自然二维简单模，另外两个因子的正则模是一维简单模，合并即得正则模的简单直和。由定理 5.5，$J(A)\subseteq I$，故 $J(A)=I$，上式也是所求半单商。

元素 $(E_{12},0)$ 非零且平方为零，但第一坐标非零，因而不在 $I$ 中。定理 5.3 说的是**幂零双边理想**包含在根基中，不是每个幂零元素都在根基中。这里第一因子中的该元素生成整个矩阵代数的双边理想：$E_{i1}E_{12}E_{2j}=E_{ij}$，这个理想含有单位，不可能幂零。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 令 $U$ 是严格上三角部分。取对角线给出满射 $A\to k^n$，核为 $U$。矩阵单位乘积只有中间指标首尾相接时才非零；故 $r$ 个严格上三角矩阵单位的非零乘积形如 $E_{ij}$，其中从 $i$ 到 $j$ 经过 $r$ 次严格增加，必有 $j-i\ge r$。于是 $U^n=0$，由定理 5.3 得 $U\subseteq J$，又因 $A/U\cong k^n$ 半单，由定理 5.5 得 $J=U$。

对 $r\ge1$，上述计算给出 $J^r$ 包含在所有满足 $j-i\ge r$ 的矩阵单位的张成空间内。反过来，若 $j-i\ge r$，可以从 $i$ 开始依次走到 $i+1,\ldots,i+r-1$，最后一步到 $j$。每一步都严格增加，沿途的 $r$ 个矩阵单位相乘恰为 $E_{ij}$，其中 $r=1$ 时直接就是 $E_{ij}$。因此所列矩阵单位确为一组基。$r=0$ 时 $J^0=A$，同一基公式恰取全部上三角矩阵单位。对 $r\le n$，可能的第一个指标 $i$ 为 $1,\ldots,n-r$，选定 $i$ 后 $j$ 有 $n-i-r+1$ 种，故
$$
\dim_k J^r=\sum_{i=1}^{n-r}(n-i-r+1)
=\frac{(n-r)(n-r+1)}2.
$$
$J^{n-1}$ 仍含 $E_{1n}$，而 $J^n=0$，故指数为 $n$。这也包含 $n=1$：$J=0$，最小正指数为 $1$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 若 $JM=0$，$M$ 就是自己的顶，由命题 5.6 它半单。反之，若 $M$ 是简单模的有限直和，则由命题 5.2，$J$ 在每一项上作用都为零，故 $JM=0$。零模也满足两边的条件。

取 $A=k[x]/(x^2)$、$M=A$、$M'=A/(x)$，令映射为取商。由于 $(x)^2=0$ 且商为半单的域，$J=(x)$。原映射的核 $k x$ 非零，$JM=kx$，$JM'=0$，所以它诱导同构 $M/JM=A/(x)\cong M'/JM'$。但是 $M$ 是二维、$M'$ 是一维，不能同构。顶把非零的根基层消去了。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 令 $B=A/I$、$K=(J(A)+I)/I$。$K$ 是 $J(A)$ 在商映射下的像，因 $J(A)$ 幂零，所以 $K$ 幂零；由定理 5.3 对 $B$ 的结论，有 $K\subseteq J(B)$。

另一方面，$B/K$ 与 $A/(J(A)+I)$ 同构，它又是半单代数 $A/J(A)$ 的一个商代数。这个商的正则模，作为 $A/J(A)$ 模，是半单正则模的商，所以由定理 4.3 它半单。它的作用通过 $B/K$，故子模与简单性的判据不变，作为自己的正则模也半单。现在由定理 5.5 对 $B$ 应用，得到 $J(B)\subseteq K$。合并两边即得公式。

此证明使用了有限维性得到的“根基幂零”和“根基商半单”，而没有假设任意环的根基都如此。例如在 $\mathbb Z$ 中，对于每个非零 $n$，取 $|n|+1$ 的任一个素因子即可找到不含 $n$ 的极大理想。故 $J(\mathbb Z)=0$；但 $\mathbb Z/p^2\mathbb Z$ 只有一个极大理想 $(p)/(p^2)$，因为包含 $(p^2)$ 的真理想只能是 $(p^2)$ 或 $(p)$。因此在不满足有限维代数假设的这个例子中，商的根基非零，不能把本题公式无条件移到任意环上。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 记 $b_0$ 为 $b\in A$ 的常数项。$b$ 在 $S=k$ 上按 $b_0$ 乘，因此
$$
f(ba,b_0\lambda)=(\varepsilon ba+b_0\lambda\varepsilon,b_0\lambda)
=b f(a,\lambda);
$$
最后用到 $b\varepsilon=b_0\varepsilon$。加法与底域线性由公式直接得到，所以 $f$ 是 $A$-线性的。再施加一次 $f$，由 $\varepsilon^2=0$ 有
$$
f^2(a,\lambda)=(\lambda\varepsilon,\lambda),\qquad
f^3(a,\lambda)=(\lambda\varepsilon,\lambda).
$$
因此稳定核是 $A\oplus0$，稳定像是 $L=\{(\lambda\varepsilon,\lambda):\lambda\in k\}$。两者交为零，且 $(a,\lambda)=(a-\lambda\varepsilon,0)+(\lambda\varepsilon,\lambda)$，和为全模。$f$ 在核上是乘 $\varepsilon$，平方为零且本身非零；在 $L$ 上则是恒等映射。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** $P_m$ 由 $1+(x^m)$ 生成，每个自同态完全由该向量的像 $b$ 决定，且任意 $b\in P_m$ 都可对应到乘法映射，因为 $(x^m)$ 消去 $P_m$。复合对应乘积，故
$$
\operatorname{End}_A(P_m)\cong k[x]/(x^m).
$$
其中常数项非零的元素可通过有限几何和求逆，常数项为零的元素幂零、不可逆。因此非单位为理想 $(x)$，自同态环局部。若 $P_m$ 拆成两个非零直和项，投影到两项是两个非单位，其和为 $1$，与局部性矛盾，故 $P_m$ 不可分解。

若 $m=N$，它就是自由模 $A$，投射。若 $m<N$，满射 $A\to P_m$ 有非零的核 $(x^m)$，且 $P_m\ne0$。若 $P_m$ 投射，该满射分裂，会使 $A=P_N$ 分解成两个非零模，与已证不可分解性矛盾。因此当且仅当 $m=N$ 时投射。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 给定的 $x$ 作用第三次必为零，故确实给出了 $A=k[x]/(x^3)$ 模。取
$$
U=\operatorname{span}_k(u_3,u_2,u_1),\qquad
V=\operatorname{span}_k(v_2,v_1+u_1).
$$
沿这两个列表，$x$ 把每个向量送到下一个，把末项送到零。因此 $U,V$ 是子模，按生成元 $u_3,v_2$ 可分别识别为 $A$ 和 $A/(x^2)$：相应的 $x$ 幂给出了各自的一组基。两个列表合在一起仍是全空间的一组基，因为把原来的 $v_1$ 替换为 $v_1+u_1$ 是可逆的基变换。所以 $M=U\oplus V$。两项都由练习 6.2 的计算知道不可分解。

对 $A/(x^m)$，按 $(x^i)/(x^m)$ 的幂次过滤，每次相邻非零商都是一维且被 $x$ 杀掉，所以 $M$ 的合成因子共五份 $A/(x)$。$A\oplus(A/(x))^2$ 的清单也是五份 $A/(x)$。但 $x$ 在 $U,V$ 上的核各一维，故在 $M$ 上的核为二维；在 $A\oplus (A/(x))^2$ 上的核为三维。模同构会把 $x$ 的核同构到 $x$ 的核，故这两个模不同构。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** $P_i$ 是只保留第 $i$ 列的上三角矩阵组成的左理想，有基 $E_{1i},\ldots,E_{ii}$。按列分解给 $A=P_1\oplus P_2\oplus P_3$，所以各项投射。例题 5.7 中的根基 $J$ 是严格上三角部分。用矩阵单位相乘可得
$$
JP_i=\operatorname{span}_k(E_{1i},\ldots,E_{i-1,i}),
$$
因为乘积 $E_{ri}E_{ii}=E_{ri}$ 使每个 $r<i$ 的项都出现，而严格上三角左乘不会产生第 $i$ 行。于是顶一维，由第 $i$ 个对角条目作用。三个顶两两不同构，因对应的 $e_i$ 在自己这类上作用为 $1$，在另两类上为零；它们就是全部简单模，因为每个简单模通过 $A/J\cong k^3$，而 $k^3$ 的正则模拆成三条坐标轴，每个简单模都是正则模的商，必是其中一轴的像。定理 6.6 给出三类投射块。

若 $f:P_i\to P_j$ 为 $A$-线性，令 $w=f(e_i)$，则 $w=e_i f(e_i)\in e_i A e_j$，而 $f(ae_i)=aw$ 完全由 $w$ 决定。反过来，当 $w\in e_iAe_j$，公式 $ae_i\mapsto aw$ 良定：若 $(a-a')e_i=0$，则 $(a-a')w=(a-a')e_iw=0$。它给出 $A$-线性映射。所以 $\operatorname{Hom}_A(P_i,P_j)\cong e_i A e_j$ 为向量空间同构。在 $T_3(k)$ 中，后者在 $i\le j$ 时为 $kE_{ij}$，在 $i>j$ 时为零，故维数分别为 $1$ 和 $0$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 与定理 6.6 的证明一样，用 $P$ 的投射性把给定的顶同构提升为 $f:P\to Q$。命题 5.6 由顶上的满射性推出 $f$ 满射，而 $Q$ 投射给出截面，故 $P=K\oplus Q'$，其中 $K=\ker f$，$Q'\cong Q$ 且 $f$ 在 $Q'$ 上为同构。取顶得到
$$
P/JP\cong K/JK\oplus Q'/JQ'.
$$
在这两个分量上，$\overline f$ 分别为零和到 $Q/JQ$ 的同构。由于 $\overline f$ 是单射，$K/JK=0$，由命题 5.6，$K=0$，于是 $P\cong Q$。该证明也覆盖一方为零的情形：若另一方的顶为零，它也为零。

回到 $A=T_2(k)$，取 $P=P_1\oplus P_2^2$。它投射，且由例题 6.7 它的顶为 $S_1\oplus S_2^2$。维数等于 $1+2\cdot2=5$。由刚证的结论，任一个具有该顶的有限维投射模都同构于这份 $P$。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 首次修正使用 $a^2=1+2\varepsilon+\varepsilon^2$ 与 $a^3=1+3\varepsilon+3\varepsilon^2+\varepsilon^3$，得到
$$
3a^2-2a^3=1-3\varepsilon^2-2\varepsilon^3.
$$
写成 $1+\eta$ 后，$\eta$ 是 $\varepsilon^2$ 的倍数，所以 $\eta^2=0$。第二次修正给出 $3(1+2\eta)-2(1+3\eta)=1$。这些式子按 $k$ 的特征解释即可，不需整数可逆。任何模 $I$ 为 $1$ 的提升 $e$ 都形如 $1+w$，其中 $w\in I$ 幂零，故 $e$ 是单位。若再要求 $e^2=e$，左乘 $e^{-1}$ 得 $e=1$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 令 $u=\sum_{i=1}^q f_i e_i$。模 $I$ 计算时，
$$
u+I=\sum_i (e_i+I)^2=\sum_i(e_i+I)=1+I.
$$
所以 $u-1$ 幂零，$u$ 由有限几何和可逆。对任意 $j$，用两组各自的正交性得到 $ue_j=f_j e_j=f_j u$；乘上 $u^{-1}$ 得 $u e_j u^{-1}=f_j$。同一个 $u$ 适用于每个 $j$，不必分别为每项构造共轭。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** $kv_1$ 是子模，因为上三角矩阵将 $v_1$ 乘成第一对角元素的标量倍。令 $P=AE_{33}$，它有基 $E_{13},E_{23},E_{33}$，是左正则模的投射直和项。按作用给
$$
p:P\to M,\qquad aE_{33}\longmapsto aE_{33}v_3+kv_1.
$$
三个基元依次映到 $0,\bar v_2,\bar v_3$，所以满射且核为 $kE_{13}$。根基 $J$ 由严格上三角矩阵组成：这一理想幂零而商为对角半单代数，第五章定理 5.5 给出它正是 $J$。因此 $JP$ 含 $E_{13}$（用 $E_{13}E_{33}=E_{13}$），覆盖条件成立。

若有 $A$-线性截面 $s$，$s(\bar v_3)$ 必为 $E_{33}+\lambda E_{13}$。但 $E_{13}\bar v_3=0$，而 $E_{13}(E_{33}+\lambda E_{13})=E_{13}\ne0$，与 $A$-线性矛盾。因此覆盖并不分裂。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** $(\varepsilon)$ 幂零且商为域，故 $J=(\varepsilon)$。左正则模 $A$ 是投射模，$\ker p=(\varepsilon^2)\subseteq JA$，于是 $p$ 是覆盖。任意 $A$-线性 $u:A\to A$ 由 $u(1)=b$ 决定，并有 $u(a)=ab$。$pu=p$ 当且仅当 $b\equiv1\pmod{(\varepsilon^2)}$：必要性由在 $1$ 上求值得到，充分性由模理想乘法。所有这样的 $b$ 恰为 $1+\lambda\varepsilon^2$，$\lambda\in k$。其逆为 $1-\lambda\varepsilon^2$，故这些映射都是自同构。当 $\lambda=0$ 或 $\lambda=1$ 得到两个不同的保目标自同构，说明唯一性不是指唯一的态射。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 若 $p$ 是投射覆盖且 $pu=p$，则对每个 $z\in P$，$z-uz$ 落在 $\ker p\subseteq JP$。所以 $u(P)+JP=P$，用第五章命题 5.6 得 $u$ 满射。由有限维性，$u$ 可逆且其逆为 $A$-线性。

反向若 $p$ 不是覆盖，核不包含于 $JP$。第 7.3 节中覆盖的等价条件给出真子模 $L\subsetneq P$ 使 $L+\ker p=P$，从而 $p|_L:L\to M$ 满射。因 $P$ 投射，可沿此满射提升 $p$，得到 $v:P\to L$ 使 $(p|_L)v=p$。将 $v$ 与包含 $L\hookrightarrow P$ 复合得自同态 $u$，则 $pu=p$，但 $u$ 的像包含于真子模 $L$，不可能可逆。这就证明了逆命题。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 左右分别乘 $e$ 把矩阵截到左上 $s\times s$ 块，其他坐标全为零；此块按普通矩阵乘法复合，所以 $eAe\cong M_s(R)$。因 $1\le s$，有 $E_{i1}e=E_{i1}$，故
$$
\sum_{i=1}^r E_{i1}eE_{1i}=\sum_{i=1}^r E_{ii}=1_A.
$$
这证明 $e$ 满。若 $A$ 按矩阵作用在列模 $N^{\oplus r}$ 上，$e$ 保留第一至第 $s$ 个分量并把其他分量置零，故所得是 $M_s(R)$ 左模 $N^{\oplus s}$。第八章的等价说明在这个角上仍足以恢复完整的 $M_r(R)$ 模。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 在 $T_2(k)$ 中，$Ae$ 由 $E_{12},E_{22}$ 张成。任意矩阵 $b$ 有 $eb=b_{22}e$，所以 $a e b=b_{22}ae$，得到 $AeA=Ae$，它就是第一列为零的上三角矩阵空间；该空间不含单位。第一个对角元素作用的一维模中，$e=E_{22}$ 作用为零，所以 $eM=0$。自然映射 $\mu_M:Ae\otimes_{eAe}0\to M$ 是零模到非零模的映射，不满射。虽然 $\eta_N$ 在每个角模上仍是同构，恢复原模的 $\mu_M$ 已经失败。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** $R$ 的根基是 $(\varepsilon)$，所以 $R\to R/(\varepsilon)$ 是其左正则模到一维模的投射覆盖。取 $e=E_{11}$ 后，$Ae$ 就是从矩阵第一列得到的左 $A$ 模 $R^2$，且作为右 $R$ 模是自由的。张量 $Ae\otimes_R R\to Ae\otimes_R R/(\varepsilon)$ 在列坐标中化为
$$
R^2\longrightarrow (R/(\varepsilon))^2,\qquad
\binom{x}{y}\longmapsto \binom{x+(\varepsilon)}{y+(\varepsilon)} .
$$
左 $A$ 在目标上按矩阵逐项约化后的矩阵作用。核为 $\varepsilon R^2$。理想 $M_2(\varepsilon R)$ 的平方为零，商为半单代数 $M_2(k)$，因此第五章定理 5.5 给出 $J(A)=M_2(\varepsilon R)$。$J(A)R^2\subseteq\varepsilon R^2$，反向包含因为 $\varepsilon I_2$ 就在 $J(A)$ 中，所以核等于 $J(A)R^2$。而 $R^2\cong Ae$ 投射，故确是覆盖。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 用 $a_i=E_{i1}$、$b_i=E_{1i}$ 作式 (8.1) 的见证。对列 $m=(m_1,\ldots,m_r)^{\mathsf T}$，$e b_i m$ 只在第一个分量中有 $m_i$。在这个角上右乘 $c$ 得 $m_i c$，再左乘 $a_i e$ 把它搬到第 $i$ 个分量。因此式 (8.3) 给出
$$
\widehat h(m)=(m_1c,\ldots,m_rc)^{\mathsf T}.
$$
这确实与矩阵左乘交换，因为每项为 $(a_{ij}m_j)c=a_{ij}(m_jc)$。若 $c$ 不在中心，取 $b\in R$ 使 $bc\ne cb$。角上的左乘映射 $\ell_c$ 满足 $\ell_c(b\cdot1)=cb$，而 $b\ell_c(1)=bc$，所以它甚至不是左 $R$-线性的，不能用来替换右乘。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 因 $J$ 幂零，定理 7.1 能将所给幂等元 $\bar e$ 提升到 $e$。在每个半单矩阵块中，$E_{11}$ 是满的，因为 $E_{j1}E_{11}E_{1j}=E_{jj}$，故 $(A/J)\bar e(A/J)=A/J$。这说明有 $x\in AeA$ 满足 $x+J=1+J$；由于 $1-x\in J$ 幂零，$x$ 可逆。理想 $AeA$ 含单位 $x^{-1}x$，故 $e$ 满。

限制商映射给出满射 $eAe\to\bar e(A/J)\bar e$，核为 $eJe$，和命题 7.2 的角商计算相同。其核幂零，而角商是在每块只保留第一个对角坐标所得的除代数直积 $\prod_\alpha D_\alpha$，因此半单。第五章定理 5.5 给出 $J(eAe)=eJe$，从而得到所需的商同构。由定理 8.1，$A$ 与 $eAe$ 的含幺左模范畴等价；若有 $r_\alpha>1$，则 $\bar e\ne1$，从而 $e\ne1$；角代数不含 $1_A$，否则 $1_A=eae$ 会推出 $e=1_A$。此时角是 $A$ 的真子空间，维数较低，原代数与角代数不可能同构。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 道路为 $e_1,e_2,e_3,a,b,ba$，分别对应 $E_{11},E_{22},E_{33},E_{21},E_{32},E_{31}$，恰是全部下三角矩阵单位。若道路 $p$ 从 $i$ 到 $j$、道路 $q$ 从 $r$ 到 $s$，矩阵单位满足 $E_{ji}E_{sr}=\delta_{is}E_{jr}$，所以乘积正对应于先走 $q$ 后走 $p$。这也涵盖长度零道路，且单位映到单位，故给出同构。

从 $1$ 出发有 $e_1,a,ba$，从 $2$ 出发有 $e_2,b$，从 $3$ 出发只有 $e_3$，故 $\dim P_1=3,\dim P_2=2,\dim P_3=1$。命题 9.3 说明取 $P_u$ 为源时，$\operatorname{Hom}_A(P_u,P_v)$ 读的是从 $v$ 到 $u$ 的道路；于是所求两个维数依次为 $1$ 和 $0$。第一个空间的非零生成映射把 $e_3$ 送到 $ba\in P_1$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 一个态射 $M(\lambda)\to M(\mu)$ 在 $u,v$ 分别是乘标量 $x,y$。与 $a$ 交换给出 $y=x$，与 $b$ 交换给出 $\lambda y=\mu x$，即 $(\lambda-\mu)x=0$。若是同构，$x=y$ 必非零，所以 $\lambda=\mu$；二者相等时恒等态射即为同构。

令 $\lambda=\mu$，每个 $x=y$ 都给自同态，且合成是标量相乘，所以自同态环为 $k$。若表示有两个非零直和项，投影到其中一项会是一个不同于 $0,1$ 的幂等自同态；域没有这种元素。因此每个 $M(\lambda)$ 均不可分解。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 从 $u$ 出发的道路恰为 $e_u,a,c,ba,da$。按终点分量列出基：在 $u$ 是 $e_u$；在 $v$ 是 $a$；在 $w$ 是 $c,ba,da$。所以维数向量按 $(u,v,w)$ 排列为 $(1,1,3)$。在 $JP_u$ 中，第一条箭为 $a$ 的道路张成 $\operatorname{span}_k(a,ba,da)\cong P_v$，第一条箭为 $c$ 的道路只剩 $kc\cong P_w$。两组道路不交且取尽所有非空道路，由左乘或式 (9.1) 得
$$
JP_u\cong P_v\oplus P_w.
$$
再取 $P_u$ 的 $w$ 分量，得到 $\dim_k\operatorname{Hom}_A(P_w,P_u)=3$。其中每个基元都给一个映射，分别把 $e_w$ 送到 $c,ba,da$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 在 $M_2$ 取 $g_1=(1,0)$、$g_2=(0,1)$。定理给 $F_0=P_1\oplus P_2\oplus P_2\oplus P_3$，两个 $P_2$ 按 $g_1,g_2$ 的次序。$F_1=P_2\oplus P_3\oplus P_3$，第一项对应 $a$、第二三项对应 $b$ 的两个起点系数。依式 (9.2)，三项的生成元分别映到
$$
(a,-e_2,0,0),\qquad (0,b,0,-e_3),\qquad (0,0,b,-e_3).
$$
例如第二个像的末项是 $-e_3$，因为 $M_b(g_1)=1$；第三个同理用 $M_b(g_2)=1$。这些值唯一决定 $A$-线性的 $D$。

在 $M_2$ 另取直和 $k g_1\oplus k(g_1-g_2)$。$M_a$ 落在第一项，$M_b$ 在第一项把 $g_1$ 送到 $1$，在第二项为零。因而 $M$ 拆为 $P_1\oplus S_2$：第一个直和项在三个顶点各有一维，两个箭都为恒等；第二个只在顶点 $2$ 有一维。对 $S_2$ 的覆盖 $P_2\to S_2$，核有基 $b$，由 $P_3\cong kb$ 表示。因此更小的分解为
$$
0\longrightarrow P_3\longrightarrow P_1\oplus P_2
\longrightarrow M\longrightarrow0.
$$
左箭头把 $e_3$ 送到 $(0,b)$；右箭头把 $P_1$ 的生成元送到 $M_1$ 的 $1$，把 $P_2$ 的生成元送到 $g_1-g_2$。这两个直和分量分别映到 $P_1$ 与 $S_2$，核正是第二分量中 $kb$，所以是所求正合列。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 由定理 9.5 有 $0\to F_1\to F_0\xrightarrow{\epsilon}P/N\to0$，两项 $F_1,F_0$ 均投射。$E$ 是 $P\oplus F_0$ 的子模。投影到 $P$ 是满射，因为每个 $p+N$ 都能沿 $\epsilon$ 提升，其核是 $\{(0,f):\epsilon(f)=0\}\cong F_1$。$P$ 投射给这满射一个截面，所以 $E\cong F_1\oplus P$，从而 $E$ 投射。

投影到 $F_0$ 也是满射，因为每个 $\epsilon(f)$ 都能沿商映射 $P\to P/N$ 提升；其核是 $\{(n,0):n\in N\}\cong N$。$F_0$ 投射又给这满射一个截面。因此 $E\cong N\oplus F_0$，$N$ 是投射模 $E$ 的直和项，故投射。比较的是两个不同的满射，其核分别为 $F_1$ 与 $N$。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** 此图中有四条长度零道路、四条箭和两条长度二道路 $ba,dc$，没有更长道路。由于 $u$ 无入箭、$w$ 无出箭，两侧乘非空道路都杀掉 $ba-dc$，而顶点幂等元只能保留它或杀掉。因此关系理想一维，$A$ 有维数 $4+4+2-1=9$。关系使长度二的两个基元的像相等但不为零，因此 $J(A)$ 有基四条箭加上它们的公共长度二道路像，维数 $5$；$J(A)^2$ 仅余公共道路的一维，$J(A)^3=0$。从 $u$ 出发的商道路基为 $e_u,a,c,ba$ 的像，从 $v$ 出发为 $e_v,b$，从 $z$ 出发为 $e_z,d$，从 $w$ 出发仅 $e_w$。故按 $(u,v,z,w)$ 排列，投射模的维数为 $(4,2,2,1)$。

在一维空间上令四个箭标量全为 $1$，则两边复合都为 $1$。只把 $d$ 改为 $0$ 时，左边还是 $1$，右边变成 $0$。这分别给出满足和不满足关系的表示，任一底域都可如此取值。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 令 $x=E_{12},y=E_{23},z=E_{13}$。矩阵单位乘法表明这三项中唯一的非零两项乘积为 $xy=z$，且所有三个因子的乘积都为零。因此 $J=kx+ky+kz$ 是幂零双边理想，$A/J\cong k$ 半单，故它正是根基；$J^2=kz$。幂等元只需取 $1$，故箭图有一个顶点和两条环 $\alpha,\beta$，代表分别选 $x,y$。在道路代数中对两环加关系
$$
\alpha^2=0,\qquad \beta\alpha=0,\qquad \beta^2=0.
$$
长度二只剩 $\alpha\beta$。每个长度至少三的词必含一个禁止的相邻对：若连续两对都等于唯一允许的 $\alpha\beta$，中间的字母必须同时为 $\beta$ 与 $\alpha$。故商由 $1,\alpha,\beta,\alpha\beta$ 张成。把二环送到 $x,y$ 承认全部关系，并将这四个张成元送到 $A$ 的一组基 $I_3,x,y,z$，所以同态是同构。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** 道路按长度依次有 $5,5,3,1$ 条，其中长度二为 $ba,dc,ed$，长度三只有 $edc$。与上一题不同，这次等同的是不同长度。在 $kQ$ 中，$ba-edc$ 两侧都不能连接非空道路，因为没有箭进入 $s$ 或从 $t$ 出发。因此关系理想仍只是一维，商维数为 $5+5+3+1-1=13$。箭理想在商中的像是根基；长度至少一、二、三的张成空间模去该关系得到
$$
\dim_k J=5+3+1-1=8,\quad
\dim_k J^2=3+1-1=3,\quad
\dim_k J^3=1.
$$
最后一式没有再减 $1$，因为关系本身不在长度三道路张成的一维空间内（它的 $ba$ 项系数非零）。所以 $edc$ 的像非零，$ba$ 的像等于它，同样非零，却属于 $J^3$。因此 $ba$ 在 $J^2/J^3$ 中的类为零。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** $P_1\to S_1$ 的核以 $a_1,a_2,c$ 为基，在顶点 $2,3$ 的作用给出 $\Omega^1S_1=S_2^{\oplus2}\oplus S_3$。覆盖它可用 $P_2^{\oplus2}\oplus P_3$，各生成元依次映到 $a_1,a_2,c$。$P_2$ 的每个副本有长度一基元 $b$，两份 $b$ 都被送到零，因为 $b a_1=b a_2=0$。顶点生成元的像线性独立，故核恰为两份 $kb$。因此 $\Omega^2S_1\cong S_3^{\oplus2}=P_3^{\oplus2}$，其覆盖可用恒等映射，无下一层核。

合成得到最短正合列
$$
0\to P_3^{\oplus2}\xrightarrow{d_2}
P_2^{\oplus2}\oplus P_3\xrightarrow{d_1}P_1\to S_1\to0.
$$
$d_1$ 的三项生成元依次映到 $a_1,a_2,c$，$d_2$ 的两个生成元依次映到 $(b,0,0),(0,b,0)$。最后的满射把 $e_1$ 送到 $S_1$ 的基向量，各长度一的基元则送到零。最短性来自非零的第二层核和后继零核，或直接用推论 10.4：原箭图最长的从 $1$ 出发的道路是 $ba_1,ba_2$，长为 $2$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 零层都是 $S_v$ 本身。顶点 $3$ 无出箭，$\Omega^n S_3=0$ 对每个 $n\ge1$ 成立。顶点 $2$ 的出箭为 $\ell,b$，所以 $\Omega^1 S_2\cong S_2\oplus S_3$；再取核时，$S_2$ 重复贡献 $S_2\oplus S_3$ 而 $S_3$ 没有贡献，故每个 $n\ge1$ 都有 $\Omega^n S_2\cong S_2\oplus S_3$。顶点 $1$ 只有箭 $a$，所以 $\Omega^1S_1\cong S_2$，从 $n=2$ 起与刚才的重复层一致，$\Omega^n S_1\cong S_2\oplus S_3$。

故 $S_3$ 投射，$S_1,S_2$ 均无有限投射分解。虽然 $J$ 再作用一次就杀掉第一层核，但取核之后用的是新的投射覆盖；它的根基重新贡献一份 $S_2$。原箭图中的任意长道路用于记录这种重复，而它们的像在 $A$ 内仍然为零。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 汇点的总映射为 $(x,y)\mapsto x+y$，所以反射在顶点 $2$ 的空间为 $\{(x,-x):x\in k\}$。以 $x$ 为这一空间上的坐标，两条新箭 $2\to1,\,2\to3$ 分别为 $x\mapsto x$ 与 $x\mapsto-x$（特征二时二者相同，但仍非零）。再反射取商 $k^2/\{(x,-x)\}$，由 $[(x,y)]\mapsto x+y$ 自然识别回 $k$。两条流入箭分别来自向两个坐标的包含，经求和识别均为恒等，因而给出与原表示的同构。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** 总映射 $(x,y,z)\mapsto(x+z,0)$ 的像是 $M_2$ 的第一条坐标轴。第二条坐标轴没有任何箭进入，且汇点没有流出箭，因此它给一份简单直和分量 $S_2$。反射得到的顶点 $2$ 空间为 $\{(x,y,-x):x,y\in k\}$，两条箭分别取 $(x,y)$ 与 $-x$。再反射时，用 $(x,y,z)\mapsto x+z$ 将 $k^3/\ker\phi_M$ 识别为一维，两个流入映射变为 $(x,y)\mapsto x$、$z\mapsto z$。恢复的是原表示在 $2$ 处仅取第一坐标轴的那部分；简单分量已经消失。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 源点的总映射为 $(x,y,z)\mapsto(x,y)$，核是第三条坐标轴，对应一份 $S_2$。总映射满射，所以余核是零；$F_2^-M$ 在顶点 $1,3$ 各留一维，在 $2$ 取零，两箭均为零。再把原源点作为汇点反射时，总映射 $k\oplus k\to0$ 的核为整个 $k^2$；恢复的两箭是到两个端点的一次坐标投影。这与原表示去掉第三坐标轴后同构。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 端点维数不变，中心的总流入空间为 $1+2+3=6$ 维，满射到 $4$ 维，故反射中心是 $2$ 维。取三个端点坐标为 $x$、$(y_1,y_2)$、$(z_1,z_2,z_3)$，例如令其总映射为 $(x,y_1,y_2,z_1)$，其中三个箭分别写入这些坐标，确为满射。原二次型值为
$$
1^2+2^2+3^2+4^2-4(1+2+3)=6 ,
$$
新值为 $1^2+2^2+3^2+2^2-2(1+2+3)=6$，与 (11.1) 后二次型保持一致。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 原列的包含在顶点 $2$ 是恒等、在 $1$ 从零进入；商映射在 $1$ 是恒等、在 $2$ 到零，所以逐点正合。汇点反射将 $S_2$ 送到零；对 $I$，总映射是恒等，核零，于是 $F_2^+I$ 只在顶点 $1$ 留一维；而对 $S_1$，总映射是 $k\to0$，核为 $k$，且新箭 $2\to1$ 是恒等。因此反射后的 $F_2^+I\to F_2^+S_1$ 在顶点 $1$ 为恒等，在 $2$ 为 $0\to k$，不是满射。由逐点正合判据，反射不在整个表示范畴上保持短正合列的右端。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 对角秩均为 $2$，且 $R_{12}=R_{23}=1$、$R_{13}=0$。用 (12.1) 可得 $m_{11}=m_{12}=m_{23}=m_{33}=1$，而 $m_{13}=m_{22}=0$。具体而言，顶点 $1$ 的第一坐标经过第一箭进入顶点 $2$ 的第一坐标，随后被第二箭杀掉，给 $I[1,2]$；顶点 $1$ 的第二坐标直接被杀掉，给 $I[1,1]$。顶点 $2$ 的第二坐标连到顶点 $3$ 的第二坐标，给 $I[2,3]$，而顶点 $3$ 的第一坐标不在入箭的像中，给 $I[3,3]$。这些坐标线逐点张成全部空间，故兼顾了秩计算及实际分裂。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 命题 12.2 给 $\operatorname{Hom}(U,V)=k$，非零态射的唯一非零分量在顶点 $3$。$V\to W$ 的非零态射只在顶点 $2$ 非零，故两者逐点复合后全为零。$V\to W'$ 的非零态射则在 $2,3$ 两点都为同一个非零标量，所以 $U\to V\to W'$ 在 $3$ 处是两个非零标量的乘积，非零。这里“每一箭都非零”不自动保证复合非零：它们的非零部分必须在同一顶点相遇。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 用符号串记录方向，初态为 $(-,+,-)$。依次在 $1,3,2,1$ 反射，方向依次为
$$
(+,+,-),\quad (+,-,+),\quad (-,+,+),\quad (+,+,+),
$$
每次所选顶点在当时确是汇点。$I[2,4]$ 首先被延长为 $I[1,4]$，接下来的 $3,2$ 都是其内部顶点，区间保持，最后反射左端 $1$ 又缩回 $I[2,4]$。$I[3,4]$ 在反射 $1$ 时没有相邻支持，保持不变；反射端点 $3$ 后缩为 $I[4,4]$；后面的反射 $2,1$ 均不与这个单点相邻，所以保持 $I[4,4]$。反射序列中没有反射过后者成为单点时所支持的顶点 $4$，因此它没有被消去。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** 若两箭非零且像是不同直线，则以两条像线作中心的两个分量，得到 $I[1,2]\oplus I[2,3]$。若它们像是同一条非零直线，调整端点基让两箭指入这条线的同一个单位坐标，得到 $I[1,3]$；再取中心的补线得到 $I[2,2]$。若仅左箭非零，则其像连同左点给 $I[1,2]$，中心补线和右点分别给 $I[2,2],I[3,3]$；若仅右箭非零，类似得到 $I[2,3]\oplus I[2,2]\oplus I[1,1]$。两箭都为零时，分解是 $I[1,1]\oplus I[2,2]^{\oplus2}\oplus I[3,3]$。两个一维端点的箭像只有零或一维的两种维数，且两条非零直线只有重合或相异两种情况，所以没有遗漏。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** 可实现时，(12.1) 的二阶差就是实际重数，必为非负。反过来，若所有差非负，就取 $\bigoplus_{a\le b}I[a,b]^{\oplus m_{ab}}$。其 $i\to j$ 的秩为 $\sum_{a=1}^{i}\sum_{b=j}^n m_{ab}$。代入二阶差，先对 $a$ 求和留下 $R_{i,b}-R_{i,b+1}$，再对 $b$ 求和正好得 $R_{ij}$（零边界使其余项消掉）。故它实现了整张表。

一个反例是三个顶点维数均为 $1$，候选 $R_{12}=R_{23}=1$、$R_{13}=0$。每个单箭秩都不超过端点维数，复合秩零也不超过两个单箭秩，但二阶差 $m_{22}=1-1-1+0=-1$，不可实现。直接看也是一样：一维空间之间的秩一映射是同构，两个复合不可能为零。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解答。** $e=E_{11}\otimes E_{11}+E_{21}\otimes E_{12}$。取 $a=E_{12}$ 时，两边均为 $E_{11}\otimes E_{12}$；取 $a=E_{21}$ 时，两边均为 $E_{21}\otimes E_{11}$，直接使用 $E_{ij}E_{kl}=\delta_{jk}E_{il}$ 即可。乘积和为 $E_{11}+E_{22}=1$。整个核对不需要除以二，特征二时完全成立。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解答。** 各因子 $A_i$ 可分时，将 $e_i\in A_i\otimes A_i$ 用两份块包含送进 $A\otimes A$ 并求和。乘积和为所有块单位之和，也就是 $1_A$。对任一块上的 $a_i$，其他块项两边都被杀掉；本块项满足第二条等式，故总和可分。反过来，将 $A$ 的可分元用 $\pi_i\otimes\pi_i$ 投影，其乘积和为 $\pi_i(1_A)=1_{A_i}$，并继续满足对 $A_i$ 中任意元素的交换等式，因为每个这样的元素有原像。因此所有块都可分。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解答。** 扩到 $\overline k$ 后，把 $g$ 写为 $\prod_j(x-\alpha_j)^{m_j}$（可先除以非零首项系数）。中国剩余定理将商拆成各 $\overline k[x]/(x-\alpha_j)^{m_j}$。当且仅当所有 $m_j=1$ 时这是域的直积；若有 $m_j>1$，该块含非零幂零元。由定理 13.4，这恰是可分条件；而根重复当且仅当是 $g'$ 的根，即 $\gcd(g,g')\ne1$。对 $g=x^n-1$，$g'=nx^{n-1}$，若 $p\nmid n$，则导数只可能在 $0$ 消失，而 $0$ 不是根；若 $p\mid n$，导数恒零且 $g$ 非常数，故不可分。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解答。** 记候选 $e=a\,1\otimes1+b\,\epsilon\otimes1+c\,1\otimes\epsilon+d\,\epsilon\otimes\epsilon$。乘积条件为 $a=1$、$b+c=0$。取外侧作用元素为 $\epsilon$，则两边之差是
$$
a(\epsilon\otimes1-1\otimes\epsilon)+(c-b)\epsilon\otimes\epsilon.
$$
在三个独立基张量上比较系数，必须有 $a=0$，矛盾。即使特征二，两项的负号变成正号，独立性仍在，结论不变。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解答。** 乘积和为 $\frac1{|G|}\sum_g gg^{-1}=1$。取 $a=h\in G$，左侧为 $\frac1{|G|}\sum_g hg\otimes g^{-1}$；令 $u=hg$，则 $g^{-1}=u^{-1}h$，和式等于外侧右乘 $h$ 的结果。群元素张成，故可分。反之若 $|G|=0$ 于 $k$，假设增广 $kG\to k$ 有左模截面，则 $1\in k$ 的像必须左乘每个 $h\in G$ 不变，因为 $k$ 是平凡模。左乘传递置换基 $G$，所以这个像只能是 $c\sum_g g$，增广为 $c|G|=0$，不可能为 $1$。由命题 13.3，代数不可分。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解答。** 取可分元 $\sum_iE_{i1}\otimes E_{1i}$，有 $h(d)=m=\sum_iE_{i1}d(E_{1i})$。$d$ 是一次循环，故 $d=\delta h(d)$。按 (14.1) 的零次微分，$\delta m(a)=am-ma$，所以答案是 $am-ma$。若采用把内导子写成 $ma-am$ 的另一符号习惯，只需把表示元改为 $-m$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解答。** 记两个块单位为 $p=(1,0),q=(0,1)$；可分元是 $p\otimes p+q\otimes q$。在给定双模上，$p$ 左作用为一、右作用为零，$q$ 左作用为零、右作用为一。故 $P(m)=pmp+qmq=0$，从而 $M^A=0$，$HH^0=0$。代数可分，定理 14.1 使所有正次 $HH^n$ 也为零。这个结果用的是指定的非对称双模，不是把 $M$ 当成交换代数的正则双模。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解答。** 对任意导子和任意 $j$，Leibniz 规则给 $d(u^j)=j u^{j-1}d(u)$，所以 $u$ 的像决定所有值。反过来，给定 $v\in A$，在多项式代表元上令 $d(g(u))=g'(u)v$。若代表元相差 $(u^p-s)h(u)$，其导数在商中为零，因为 $(u^p-s)'=0$，所以这个定义良好且满足 Leibniz 规则。故导子空间与 $A$ 一一对应。内导子在交换代数上全零，因而 $\dim_k HH^1=p$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解答。** 设 $d(\epsilon)=a+b\epsilon$，关系的导数是 $0=d(\epsilon^2)=2\epsilon d(\epsilon)=2a\epsilon$。这一式也是充分的：在多项式环指定该生成元的像后，关系理想的导数在商中为零，故导子可降下来。若特征不为二，需 $a=0$，剩一维；若特征为二，$a,b$ 都可自由取值，得二维。由于 $A$ 交换，内导子仍全零，所以这些数就是 $HH^1$ 的维数。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解答。** 只需在 $\{1,\epsilon\}$ 的三元基输入上检查 $\delta c$。若有一个输入为 $1$，相邻两项因单位律相消，其余含 $1$ 的 $c$ 项为零。例如中间输入为 $1$ 时，剩下 $-c(a,b)+c(a,b)=0$；在首末端也相同。在全 $\epsilon$ 的输入上，中间项因 $\epsilon^2=0$ 为零，首末项为 $\epsilon\cdot1-1\cdot\epsilon=0$。所以 $c$ 是循环。若 $c=\delta g$，则
$$
c(\epsilon,\epsilon)=\epsilon g(\epsilon)-g(\epsilon^2)+g(\epsilon)\epsilon
=2\epsilon g(\epsilon)\in(\epsilon),
$$
然而左端是 $1$，不在这个理想中。故不是边界，包括特征二时也一样。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解答。** 四个基向量分次依次为 $2,0,1,2$，故 $V_0=\langle v_1\rangle$、$V_1=\langle v_2\rangle$、$V_2=\langle v_0,v_3\rangle$。若 $W$ 是非零子模，选 $w\in W$，让其展开中出现的最小步数 $j$ 在所有 $W$ 的非零向量中尽量小。可写 $w=p(T)v_j$，其中 $p(0)\ne0$。算子 $p(T)$ 有一个多项式逆：提出非零常数，剩下单位加幂零算子，再用有限几何级数求逆。$W$ 对 $T$ 稳定，所以 $v_j\in W$，因而包含整个从 $v_j$ 开始的尾链；按 $j$ 的最小性它又在这尾链内。零子模是空尾链。尽管 $v_0,v_3$ 同分次，$Tv_0=v_1\ne0$ 而 $Tv_3=0$，互换二者不能与 $T$ 交换，所以不可能是模自同构。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解答。** 按 (15.3) 要把实际分次 $i+r-1$ 移回起点 $i$。因此对 $i=0,1,2$，$b_{i,1}$ 的三元组是 $(1,2,1)$，$b_{i,2}$ 是 $(1,2,0)$，$b_{i,3}$ 是 $(1,0,0)$，$b_{i,4}$ 全零。按 $r$ 相邻作差得长度一的重数 $(0,0,1)$，长度二为 $(0,2,0)$，长度三为 $(1,0,0)$。所以分解为
$$
C(2,1)\oplus C(1,2)^{\oplus2}\oplus C(0,3).
$$
总维数 $1+2\cdot2+3=8$，与四个给定分层维数之和 $4+3+1+0=8$ 相同。若把每层的同一实际分次直接相减，会把不同起点的链混在一起。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解答。** 写较短链的基为 $v_p$、较长链的基为 $w_p$。短到长时，生成元的像必须被 $T^4$ 杀死，且在分次 $0$，所以只可取 $w_3$ 的倍数；基映射为 $v_p\mapsto T^p w_3$。长到短时，目标已被 $T^5$ 杀死；分次 $0$ 有 $v_0,v_3$，给出两条基映射 $w_p\mapsto T^pv_0$ 与 $w_p\mapsto T^pv_3$。对长链的自同态，基为恒等映射 $I$ 和 $u=T^3$，后者满足 $u^2=T^6=0$；因此 $(I+u)(I-u)=I$。把较长链的第一个基向量送到它自身加上第三步基向量的是 $I+u$，所以可逆。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解答。** $T^2v_0=v_2\ne0$ 且 $T^3=0$，以 $v=v_0,d=3$ 用 (15.2)。取 $\varphi$ 在 $v_2$ 为 $1$，在其他三个基向量为 $0$。对 $x$，首项因 $T^2x=0$ 消失，第二项为 $\varphi(Tx)Tv_0=v_1$，第三项因 $\varphi(x)=0$ 消失。因此 $P(x)=v_1$，补链由 $x-v_1$ 生成。它的分次为 $1$，且 $T(x-v_1)=v_2-v_2=0$，是一项 $C(1,1)$。整体为 $C(0,3)\oplus C(1,1)$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解答。** 取 $C(0,1)$ 与 $C(1,1)$。两者都是一维的 $T=0$，普通秩列都为 $1,0,0,\ldots$。但前者的顶点幂等元 $e_0$ 作用为恒等，后者为零（因为 $s\ge2$ 两顶点不同），所以任何保持模作用的映射都不能给同构。另一方面直和中 $T$ 逐分量作用，所以 $\ker T$ 是各条链的核的直和；每条非零链的核恰由末端生成一维，故核维数就是链条数，起点和长度对此总数无影响。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 模 $3$ 加顶点指标，逐次应用 (16.1) 得
$$
C(1,2),\ C(0,3),\ C(0,2),\ C(2,3),\ C(2,2),\ C(1,3),\ C(1,2).
$$
奇数步长三不能回到原链；偶数步的起点先为 $0$、再为 $2$，第六步才返回 $1$，故周期六。第零投射项 $P_1$ 覆盖 $C(1,2)$，其核由第 $2$ 步生成，落在顶点 $0$，所以第一个投射间映射为 $P_0\to P_1$，将 $e_0$ 送到 $P_1$ 的第 $2$ 步。再用这个 $P_0$ 覆盖长度三的核，其自己的核由第 $3$ 步生成，仍落在顶点 $0$。第二个投射间映射是 $P_0\to P_0$，把源的 $e_0$ 送到目标的第 $3$ 步。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** $C(0,3)$ 的长度为 $N/2$，每步长度保持为三，起点模五加三。最小正整数 $d$ 使 $3d\equiv0\pmod5$ 是 $d=5$，因此可有奇数周期。$C(0,2)$ 的长度在二与四之间交替，奇数步不可能同构于原链。每过两步起点模五加六，最小需要五次这样的两步，故周期为十。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** 对 $i=0,\ell=1$，第 $2q$ 项的起点模三等于 $q$，第 $2q+1$ 项等于 $q+1$。所以在次数 $0$ 到 $7$，唯一的非零目标依次是
$$
S_0,\ S_1,\ S_1,\ S_2,\ S_2,\ S_0,\ S_0,\ S_1,
$$
相应 Ext 空间都为一维，其他简单模为零。$S_0$ 在次数五已再现，但次数六是 $S_0$，不等于第一个 $S_1$ 所在的次数一，故五不是整个编号序列的周期。正周期一到四均不能让次数零的 $S_0$ 重现；公式表明平移六保持整个序列，所以最小周期为六，等于核的同构周期。只看一个目标首次再现，不能判断周期。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** $C(i,N)=Ae_i=P_i$ 是正则模的投射直和项，用恒等映射为覆盖，核为零。于是其 $\operatorname{Ext}^0$ 到 $S_j$ 为 $\operatorname{Hom}(P_i,S_j)\simeq e_iS_j$，即 $i=j$ 时一维，其他为零；正次数一律为零。对 $C(i,N-1)$，第一核为 $C(i+N-1,1)$，第二核为 $C(i+N,N-1)$，之后长度重复在 $1,N-1$ 之间，始终严格小于 $N$ 且非零，因此始终非投射。每个次数也都存在目标简单模使 (16.5) 给出非零 Ext，故不存在有限投射分解。有限维数只约束每一项内部的大小，不等于能在有限次覆盖后停止。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 两链的覆盖可取直和，对 $S_1$ 取 Hom 时也分成两个上链复形的直和，故 Ext 维数相加。对第一链，第 $1,2$ 次的投射起点均为 $1$（模三）；对第二链，第 $1$ 次起点为 $2+2\equiv1$，第 $2$ 次为 $2+4\equiv0$。所以所问两维数分别为 $1+1=2$ 与 $1+0=1$。任何奇数步后，第一链会变成长三，而第二链始终长二；原模的链长只有一和二，不能通过交换直和因子回到原样。第一链的最小周期为六，第二链为三，且两种长度在可能返回的偶数步互异，所以整体周期为六。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 题解。** 令 $\ell$ 取 $x^{r-1}$ 的系数。在单项式基中，$\ell(x^ix^j)$ 等于 $1$ 恰在 $i+j=r-1$，其他处为零；配对矩阵是反对角置换矩阵，故非退化。代数交换使泛函对称，于是 $\nu_\ell$ 为恒等。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 题解。** 迹配对中，$E_{ij}$ 与 $E_{ji}$ 的配对为一，它与其他矩阵单位配对为零，故非退化；迹的循环性给对称。按变更公式，$\nu_{\ell'}(a)=DaD^{-1}$，因此 $\nu_{\ell'}(E_{12})=\tfrac12 E_{12}$。这次的自同构不是恒等，但它仍是内自同构，没有改变代数本来对称的事实。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 题解。** $(\Theta_\ell(a)\cdot x)(b)=\Theta_\ell(a)(xb)=\ell(xba)=\ell(ba\nu_\ell(x))=\Theta_\ell(a\nu_\ell(x))(b)$。因此由该同构识别时，左作用还是 $x a$，右作用却成为 $a\nu_\ell(x)$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 题解。** 若 $\ker\ell$ 包含非零左理想 $L$，任取非零 $a\in L$，则所有 $\ell(ba)=0$，所以右边有核。反过来，若配对退化，有限维给出某个非零 $a$ 使 $\ell(ba)=0$ 对所有 $b$。此时 $Aa$ 是含 $a$ 的非零左理想，又整个落在 $\ker\ell$，证毕。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 题解。** 按 $E_{11},E_{12},E_{22}$ 排基，令 $\ell$ 在它们上的值为 $u,v,w$。由矩阵单位乘法，配对矩阵为
$$
\begin{pmatrix}u&v&0\\0&0&v\\0&0&w\end{pmatrix}.
$$
后两行都支持在最后一列，秩至多二，对任意 $u,v,w$ 都退化。因此没有 Frobenius 泛函；有单位和有限维并不强迫正则模与对偶同构。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 题解。** 有 $\nu_\ell(x)=(-1)^{-3}x=-x$、$\nu_\ell(y)=(-1)^2y=y$。在特征不为二时，这在正次一阶商上不为恒等，因此不是内自同构，代数不对称，虽已由顶次配对知道它是 Frobenius 的。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 题解。** 对 $(4,7)$，$m-1=3,n-1=6$ 都是 $3$ 的倍数，故两比例为一，代数对称。对 $(4,5)$，$m-1=3$ 而 $n-1=4$ 不是倍数，$\nu_\ell(x)=q^{-4}x$ 不等于 $x$，故不对称。关键不是 $q$ 单独有限阶，而是阶能否整除两个截断指数减一。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 题解。** 二维外代数满足 $x^2=y^2=0$、$yx=-xy$，即 $m=n=2,q=-1$。两条定理都给生成元乘以 $-1$。特征不为二时它在一阶商非恒等，所以不对称；特征二时 $-1=1$，交换规则变为 $yx=xy$，顶次配对对称。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 题解。** 左乘 $x$ 将每个 $i<m-1$ 的单项式送到不同的 $x^{i+1}y^j$，不能相互抵消；被湮灭便要求只剩 $i=m-1$ 的项。左乘 $y$ 类似地将 $j<n-1$ 的项各乘一个非零 $q^i$ 再把 $j$ 增一，因此再要求 $j=n-1$。最高单项式确实被二者湮灭。右乘 $x,y$ 只在同样的指标平移上改变非零比例，故右侧答案相同。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 题解。** 由乘法性，
$\nu_\ell(x^iy^j)=q^{(m-1)j-(n-1)i}x^iy^j$。
若不是最高项，变换后仍不是最高项，$\ell$ 都取零；若 $(i,j)=(m-1,n-1)$，指数恰抵消，保留系数。因此 $\ell\circ\nu_\ell=\ell$，这也与上一章定义式令右因子为一得到的结论一致。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 题解。** 进入箭是 $I[2,5]\to I[2,4]$（截短）与 $I[3,4]\to I[2,4]$（延伸），离开箭是 $I[2,4]\to I[1,4]$（延伸）与 $I[2,4]\to I[2,3]$（截短）。定理 19.1 说明再远一个端点便可分解，所以没有漏项。平移把两端都加一，得 $I[3,5]$；逆平移是以 $I[2,4]$ 为左端的殆分裂序列的右端，得 $I[1,3]$。两个端点都不碰相应的投射与内射边界。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 题解。** 先向左扩三步至 $I[1,6]$，再向右截短两步至 $I[1,4]$，路为
$$
I[4,6]\to I[3,6]\to I[2,6]\to I[1,6]\to I[1,5]\to I[1,4].
$$
每一步都保留顶点 $4$，所以复合在 $4$ 取恒等且只在此点可能非零，等于基态射，像是 $I[4,4]$。任何通过区间并全用不可约箭的路径，每步恰改变一个端点一格；首末左端相差三格、右端相差两格，因而任一路径恰为五步，不能插入额外的不可约箭仍回到同一目标。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 题解。** 套 (19.3) 得
$$
0\to I[3,3]\to I[2,3]\to I[2,2]\to0,
$$
第二个中项 $I[3,2]$ 为零。顶点 $2$ 上非零箭是右侧的 $k\to k$ 恒等，顶点 $3$ 上非零箭是左侧的 $k\to k$ 恒等；其余顶点全零，所以逐点正合。若有截面 $I[2,2]\to I[2,3]$，它要在顶点 $2$ 非零，但顶点 $2\to3$ 在源上为零、在目标上为恒等，交换条件迫使该分量为零。这证明不分裂；殆分裂性既可用定理 19.2，也可直接看：其他有非零箭到 $I[2,2]$ 的区间一定从 $2$ 开始且至少到 $3$，能经 $I[2,3]$ 截短；其他接收从 $I[3,3]$ 非零箭的区间一定止于 $3$ 且至少含 $2$，能经 $I[2,3]$ 延伸。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 题解。** $I[1,4]$ 的左端早于目标左端，故 (19.1) 给出第三分量为零。以 $I[2,4]$ 为右端时，(19.3) 的中项为 $I[2,5]\oplus I[3,4]$。取从 $W$ 到它的矩阵：第一源分量截短到第一目标分量，第二源分量恒等到第二目标分量，其余块为零。再接出箭，得到所给的两支基态射。若从 $I[2,4]$ 取任意回到 $W$ 的映射，进入前两分量的块由 (19.1) 为零，进入第三分量的块则被原映射杀掉。因此任何复合都为零，无右逆。注意原映射仍是满射，因为其第一分量是逐点满的截短。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 题解。** 对右端 $I[2,3]$，公式要求 $2<c\le4\le d$。四个维数依次为 $1,0,1,0$：第二个区间从 $2$ 起，限制映射已经满；第四个区间不含 $4$，余核的目标就为零。对第一项，生成序列为
$$
0\to I[3,4]\to I[2,4]\oplus I[3,3]\to I[2,3]\to0,
$$
正是 (19.3)。对第三项则为 $0\to I[4,4]\to I[2,4]\to I[2,3]\to0$，因为第二中项空掉。在后一序列中，基态射 $I[3,3]\to I[2,3]$ 不分裂也不可能经过 $I[2,4]$（右端 $4$ 超过源右端 $3$），故不殆分裂。这也直接区分了一维 Ext 的非零类与殆分裂性质。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 题解。** 第一条路是 $I[3,5]\to I[2,5]\to I[2,4]$，第二条是 $I[3,5]\to I[3,4]\to I[2,4]$。都在顶点 $3,4$ 上取恒等，其余点取零，像是 $I[3,4]$。缩放后二者的复合分别为原基态射乘 $\lambda\mu$ 与 $\eta\theta$；原基态射非零，所以保持交换关系恰当且仅当 $\lambda\mu=\eta\theta$，不必另外约束任一单箭。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 题解。** 用 $DLDLL$：从 $I[4,5]$ 截为 $I[4,4]$，再到 $I[3,4]$，再截为 $I[3,3]$，最后向左扩到 $I[1,3]$。第二、三步构成 (20.2)，所以此路为零。交换相邻的 $DL$ 得
$$
DLDLL=LDDLL=LDLDL=LLDDL=LLDLD=LLLDD.
$$
每次交换前 $D$ 有定义（起点至少有两格）、紧随的 $L$ 有定义（左端大于一），因此正处于 (20.1) 的内部方格，而没有擅自交换穿过一个未定义的箭。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 题解。** 用 (20.6) 得
$$
\dim(E/J)=10,\qquad\dim(J/J^2)=12,\qquad
\dim(J^2/J^3)=9,\qquad\dim(J^3/J^4)=4,
$$
较高次为零。总和 $35$ 对应从四种顶点选可重复的弱递增四元组。举例 $I[4,4]\to I[3,4]\to I[2,4]\to I[1,4]$ 三步都保留顶点 $4$，所以复合非零，由三个不同对象间的基态射块相乘给出，确在 $J^3$，但不在已为零的 $J^4$。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 题解。** 右端均为 $4$，左端较晚的区间可映向左端较早的区间，反方向的 Hom 为零。按给定顺序排列分块，得到上三角块代数
$$
\begin{pmatrix}
k & k^{1\times2} & k\\
0 & M_2(k) & k^{2\times1}\\
0&0&k
\end{pmatrix}.
$$
相容基态射在顶点 $4$ 的值尽为一，故乘法就是通常的分块矩阵乘法。严格上三角块构成幂零理想，商为 $k\times M_2(k)\times k$，所以它就是根基。两个严格上三角块乘积只能落到第 $(1,3)$ 块，且可用行向量 $(s,0)$ 与列向量 $(1,0)^\mathsf{T}$ 取得任意 $s$。因此 $J^2$ 为该一维块、$J^3=0$，逐层维数为 $6,4,1$。两份同构区间之间的基变换属于对角矩阵块，不可按“对角线以外”逐单个坐标误删。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 题解。** 总直和中，$U\to V$ 要左端减一、右端减一，路径两步且保留顶点 $2,3$；可具体经 $I[1,4]$ 复合。由 (20.5)，这个基态射的非零层是 $J^2/J^3$。只取 $U\oplus V$ 后，$\operatorname{Hom}(U,V)$ 仍是一维，而 $\operatorname{Hom}(V,U)=0$，双方自身的端同态都只有标量。此时根基仅为 $U\to V$ 的非对角块，不能再与任何非对角块拼接，平方为零，非零层改为 $J/J^2$。变化来自可用于因子分解的中间对象，而不是原来两对象之间的线性态射集合。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

此处 \(u=X-Y,\ v=X+Y\)，在对角上 \(v\) 给 \(2x\)。若 \(\operatorname{char}k=2\)，导数为零，所以每一正次群都是二维的 \(A\)，无论 \(a\) 为何。若 \(\operatorname{char}k\ne2\) 且 \(a=0\)，\(2xA=xA\)，且 \(\operatorname{Ann}(2x)=kx\)。故奇次为 \(kx\)、正偶次为 \(A/(x)\cong k\)。若 \(\operatorname{char}k\ne2\) 且 \(a\ne0\)，则 \(x^{-1}=x/a\) 使 \(2x\) 为单位，所有正次群消失。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

令 \(g=x^2-1\)，则 \(g^2=0\)，且 \(x^2=1+g\) 可逆（逆为 \(1-g\)），所以 \(x\) 可逆。\(s=4xg\) 的理想等于 \(gA\)，故正偶次为 \(A/gA\cong \mathbb Q[X]/(X^2-1)\)。若某个多项式 \(P\) 的剩余类被 \(g\) 消去，则在 \(\mathbb Q[X]\) 中 \((X^2-1)^2\) 整除 \((X^2-1)P\)，等价于 \(X^2-1\) 整除 \(P\)。故 \(\operatorname{Ann}(s)=gA\)，并且乘 \(g\) 从 \(A/gA\) 到 \(gA\) 是同构。两种正次数均为二维。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

特征 \(p\) 下 \(f'(X)=pX^{p-1}=0\)，因此周期上链的每支微分为零，所有次数都等于 \(A\)，维数 \(p\)。若 \(f\) 不可约，\(A\) 是一个域，但它对 \(k\) 是不可分扩张：在代数闭包中 \(X^p-a=(X-\alpha)^p\)。第十四章要求的是 \(k\)-可分性，不是只要求 \(A\) 作为抽象环没有幂零元，因此没有矛盾。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

若 \(D(x)=d\)，则 Leibniz 律逐次给 \(D(x^a)=a x^{a-1}d\)，所以 \(D(P(x))=P'(x)d\)。它能降到商必要地满足 \(f'(x)d=0\)。此条件也是充分的：若 \(P\) 增加 \(fQ\)，则导数增加 \(f'Q+fQ'\)，在 \(A\) 中乘 \(d\) 后为零，因此定义与代表元无关。于是导子由 \(\operatorname{Ann}_A(f'(x))\) 一一给出。交换代数的内导子全为零，又第十四章的一次余循环正是导子，所以与 \(HH^1\) 相符。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

用右 \(B\)-模 \(A\) 张量 \(P\)，每个 \(A\otimes_B B\cong A\)，微分 \(d_q\) 在奇数阶为 \(0\)，在正偶数阶为乘 \(s=f'(x)\)。因此 \(HH_0=A\)，对 \(r\ge0\) 有 \(HH_{2r+1}=A/sA\)，而对 \(r\ge1\) 有 \(HH_{2r}=\operatorname{Ann}_A(s)\)。与上同调相比，正次数的奇偶角色互换，因为边界来自高一阶，而不是低一阶。张量比较映射及其同伦，也说明这里和标准 bar 链群计算一致。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

由于 \(x^m=\varepsilon b(x)\)，当 \(a+s<m\) 时，两个基单项式的乘法不变；当 \(a+s\ge m\) 时，乘积是 \(\varepsilon x^{a+s-m}b(x)\)。已经带一个 \(\varepsilon\)，所以其中的系数可按 \(x^m=0\) 降到 \(A\)。由此一阶变化是二上链 \(T_b=bT\)。乘一个任意 \(b\in A\) 与左右乘法及 Hochschild 微分相容（因 \(A\) 交换），故它也是余循环。比较映射中只有 \(a=m-1\) 给到 \(T(x^{m-1},x)=1\)，于是 \((T_b\Phi_2)(1)=b\)，其二次类就是 \(b\tau\)。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

在 \(\Phi_2(1)\) 的第 \(a\) 项，杯积的输出是 \(D(x^a)E(x)x^{m-1-a}=a x^{m-2}de\)。求和得
\[
 [D]\smile[E]=\binom m2 x^{m-2}de\,\tau.
\]
此式也含 \(D=E\)。特征二时即使从分次交换得到 \([D]^2=-[D]^2\)，两边本来就相同，不能约去二；上述直接计算显示平方是否为零由 \(\binom m2\) 以及 \(d^2\) 等共同决定。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

特征二时三个 \(m\) 都在 \(k\) 中等于零，所以 \(D(x)=1\) 的类是 \(\eta\)。系数 \(\binom22,\binom42,\binom62\) 在 \(k\) 中分别为 \(1,0,1\)，于是
\[
 \eta^2=\tau\ (m=2),\qquad
 \eta^2=0\ (m=4),\qquad
 \eta^2=x^4\tau\ (m=6).
\]
第一式中的 \(\tau\) 直接由 \(\eta\) 生成，可消去，得到 \(k[x,\eta]/(x^2)\)。第三式右边的系数 \(x^4\) 不是单位，不能反解 \(\tau\)；例如再模去 \(x\)，仍有非零的二次生成元 \(\tau\) 而 \(\eta^2=0\)，所以次数二不能仅由次数一生成。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

在 \(m\ne0\) 的情形，零次维数 \(m\)，每个正次维数 \(m-1\)，故
\(H(z)=m+(m-1)z/(1-z)\)。在 \(m=0\) 的情形，每次都是 \(m\) 维，所以 \(H(z)=m/(1-z)\)。后一公式在任意特征整除 \(m\) 时只记录这些维数。例如固定 \(m=6\)，特征二、三均给 \(6/(1-z)\)，但前者 \(\eta^2=x^4\tau\ne0\)，后者 \(\binom62=15=0\) 于 \(k\) 使 \(\eta^2=0\)。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

任何这样的映射都要送 \(x\) 到 \(y+\varepsilon h(y)\)，其中 \(h\) 可用次数小于 \(m\) 的代表元。计算
\[
 (y+\varepsilon h)^m-\varepsilon b(y+\varepsilon h)
   =\varepsilon\bigl(c(y)+m y^{m-1}h(y)-b(y)\bigr).
\]
由 \(A_c\) 在 \(R\) 上自由，右侧为零当且仅当括号模 \(\varepsilon\) 后在 \(A\) 中为零，也就是 \(b-c=m x^{m-1}h\)。若该条件成立，映射的矩阵模 \(\varepsilon\) 后为单位阵；写成 \(I+\varepsilon M\) 后其逆矩阵是 \(I-\varepsilon M\)，故这是双射的代数同态。反向条件由同一必要等式给出。第 1 题把 \(b,c\) 送到二次类 \(b\tau,c\tau\)，它们相等当且仅当差落在正偶次的系数理想 \((mx^{m-1})\)，正合这个判据。

</div>
