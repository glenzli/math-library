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

此处 $u=X-Y,\ v=X+Y$，在对角上 $v$ 给 $2x$。若 $\operatorname{char}k=2$，导数为零，所以每一正次群都是二维的 $A$，无论 $a$ 为何。若 $\operatorname{char}k\ne2$ 且 $a=0$，$2xA=xA$，且 $\operatorname{Ann}(2x)=kx$。故奇次为 $kx$、正偶次为 $A/(x)\cong k$。若 $\operatorname{char}k\ne2$ 且 $a\ne0$，则 $x^{-1}=x/a$ 使 $2x$ 为单位，所有正次群消失。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

令 $g=x^2-1$，则 $g^2=0$，且 $x^2=1+g$ 可逆（逆为 $1-g$），所以 $x$ 可逆。$s=4xg$ 的理想等于 $gA$，故正偶次为 $A/gA\cong \mathbb Q[X]/(X^2-1)$。若某个多项式 $P$ 的剩余类被 $g$ 消去，则在 $\mathbb Q[X]$ 中 $(X^2-1)^2$ 整除 $(X^2-1)P$，等价于 $X^2-1$ 整除 $P$。故 $\operatorname{Ann}(s)=gA$，并且乘 $g$ 从 $A/gA$ 到 $gA$ 是同构。两种正次数均为二维。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

特征 $p$ 下 $f'(X)=pX^{p-1}=0$，因此周期上链的每支微分为零，所有次数都等于 $A$，维数 $p$。若 $f$ 不可约，$A$ 是一个域，但它对 $k$ 是不可分扩张：在代数闭包中 $X^p-a=(X-\alpha)^p$。第十四章要求的是 $k$-可分性，不是只要求 $A$ 作为抽象环没有幂零元，因此没有矛盾。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

若 $D(x)=d$，则 Leibniz 律逐次给 $D(x^a)=a x^{a-1}d$，所以 $D(P(x))=P'(x)d$。它能降到商必要地满足 $f'(x)d=0$。此条件也是充分的：若 $P$ 增加 $fQ$，则导数增加 $f'Q+fQ'$，在 $A$ 中乘 $d$ 后为零，因此定义与代表元无关。于是导子由 $\operatorname{Ann}_A(f'(x))$ 一一给出。交换代数的内导子全为零，又第十四章的一次余循环正是导子，所以与 $HH^1$ 相符。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

用右 $B$-模 $A$ 张量 $P$，每个 $A\otimes_B B\cong A$，微分 $d_q$ 在奇数阶为 $0$，在正偶数阶为乘 $s=f'(x)$。因此 $HH_0=A$，对 $r\ge0$ 有 $HH_{2r+1}=A/sA$，而对 $r\ge1$ 有 $HH_{2r}=\operatorname{Ann}_A(s)$。与上同调相比，正次数的奇偶角色互换，因为边界来自高一阶，而不是低一阶。张量比较映射及其同伦，也说明这里和标准 bar 链群计算一致。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

由于 $x^m=\varepsilon b(x)$，当 $a+s<m$ 时，两个基单项式的乘法不变；当 $a+s\ge m$ 时，乘积是 $\varepsilon x^{a+s-m}b(x)$。已经带一个 $\varepsilon$，所以其中的系数可按 $x^m=0$ 降到 $A$。由此一阶变化是二上链 $T_b=bT$。乘一个任意 $b\in A$ 与左右乘法及 Hochschild 微分相容（因 $A$ 交换），故它也是余循环。比较映射中只有 $a=m-1$ 给到 $T(x^{m-1},x)=1$，于是 $(T_b\Phi_2)(1)=b$，其二次类就是 $b\tau$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

在 $\Phi_2(1)$ 的第 $a$ 项，杯积的输出是 $D(x^a)E(x)x^{m-1-a}=a x^{m-2}de$。求和得
$$
 [D]\smile[E]=\binom m2 x^{m-2}de\,\tau.
$$
此式也含 $D=E$。特征二时即使从分次交换得到 $[D]^2=-[D]^2$，两边本来就相同，不能约去二；上述直接计算显示平方是否为零由 $\binom m2$ 以及 $d^2$ 等共同决定。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

特征二时三个 $m$ 都在 $k$ 中等于零，所以 $D(x)=1$ 的类是 $\eta$。系数 $\binom22,\binom42,\binom62$ 在 $k$ 中分别为 $1,0,1$，于是
$$
 \eta^2=\tau\ (m=2),\qquad
 \eta^2=0\ (m=4),\qquad
 \eta^2=x^4\tau\ (m=6).
$$
第一式中的 $\tau$ 直接由 $\eta$ 生成，可消去，得到 $k[x,\eta]/(x^2)$。第三式右边的系数 $x^4$ 不是单位，不能反解 $\tau$；例如再模去 $x$，仍有非零的二次生成元 $\tau$ 而 $\eta^2=0$，所以次数二不能仅由次数一生成。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

在 $m\ne0$ 的情形，零次维数 $m$，每个正次维数 $m-1$，故
$H(z)=m+(m-1)z/(1-z)$。在 $m=0$ 的情形，每次都是 $m$ 维，所以 $H(z)=m/(1-z)$。后一公式在任意特征整除 $m$ 时只记录这些维数。例如固定 $m=6$，特征二、三均给 $6/(1-z)$，但前者 $\eta^2=x^4\tau\ne0$，后者 $\binom62=15=0$ 于 $k$ 使 $\eta^2=0$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

任何这样的映射都要送 $x$ 到 $y+\varepsilon h(y)$，其中 $h$ 可用次数小于 $m$ 的代表元。计算
$$
 (y+\varepsilon h)^m-\varepsilon b(y+\varepsilon h)
   =\varepsilon\bigl(c(y)+m y^{m-1}h(y)-b(y)\bigr).
$$
由 $A_c$ 在 $R$ 上自由，右侧为零当且仅当括号模 $\varepsilon$ 后在 $A$ 中为零，也就是 $b-c=m x^{m-1}h$。若该条件成立，映射的矩阵模 $\varepsilon$ 后为单位阵；写成 $I+\varepsilon M$ 后其逆矩阵是 $I-\varepsilon M$，故这是双射的代数同态。反向条件由同一必要等式给出。第 1 题把 $b,c$ 送到二次类 $b\tau,c\tau$，它们相等当且仅当差落在正偶次的系数理想 $(mx^{m-1})$，正合这个判据。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1.** 截面的第一分量恒是恒等，第二分量必须是导子 $d:S\to I$：把乘积展开，$I^2=0$ 正好让乘法条件变成 Leibniz 公式。令 $m=r u+t v$，由左右作用的定义，

$$
s m-m s=(a-b)r u+(b-a)t v\qquad(s=(a,b)).
$$

这给任意 $r,t\in k$ 的导子，并在 $(1,0)$ 上取 $r u-t v$。反过来，任一导子满足 $d(1,1)=0$，故由 $d(1,0)$ 唯一确定，并且上式能取遍 $I$。因此全部截面就是 $s\mapsto(s,s m-m s)$。按平方零的共轭公式，$(1,-m)$ 将标准截面变为这个截面；其逆是 $(1,m)$，其中 $1$ 是 $S$ 的单位。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2.** 写 $L(X)=X_{12}E_{11}$，缺陷除去 $\varepsilon$ 后为 $X L(Y)-L(XY)+L(X)Y$。令 $m=\sum_i E_{i1}L(E_{1i})=E_{21}$。把缺陷代入 $h$，第一项平均后仍是 $L(X)$，最后一项是 $mX$；中间由可分元等式变成 $-Xm$。因此若 $X=\begin{pmatrix}a&b\\c&d\end{pmatrix}$，则

$$
h(X)=\varepsilon\bigl(L(X)-Xm+mX\bigr)
=\varepsilon\begin{pmatrix}0&0\\a-d&b\end{pmatrix}.
$$

重新选出的截面是 $\sigma(X)-h(X)=X+\varepsilon(Xm-mX)$，即 $(1-\varepsilon E_{21})X(1+\varepsilon E_{21})$。这个校正未必把线性截面变回预选的常系数截面本身，只保证回到某个代数截面。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3.** 写 $N=U-1$，有 $N^2=abE_{13}$、$N^3=0$，故 $U^{-1}=1-N+N^2$。逐项乘得

$$
\begin{aligned}
U E_{11}U^{-1}&=E_{11}-aE_{12}+(ab-c)E_{13},\\
U E_{22}U^{-1}&=E_{22}+aE_{12}-bE_{23}-abE_{13},\\
U E_{33}U^{-1}&=E_{33}+bE_{23}+cE_{13}.
\end{aligned}
$$

三者仍正交且和为单位，这是共轭保乘法的直接结果。由第二个像的 $(1,2)$ 项得到 $a$，第三个像的 $(2,3)$、$(1,3)$ 项分别给 $b,c$，所以共轭元在本例唯一。每个截面都由这样的共轭得到，因而有限域情形共有 $q^3$ 个。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4.** $J=\varepsilon M_n(k)+\varepsilon^2 M_n(k)$，它幂零且商为半单的 $M_n(k)$，故确为根基；其维数为 $2n^2$。若 $j=\varepsilon X+\varepsilon^2Y$ 与所有常系数矩阵交换，比较两个 $\varepsilon$ 次数的系数，$X,Y$ 都必须与每个矩阵单位交换。先与各 $E_{ii}$ 交换迫使它们为对角矩阵，再与各 $E_{ij}$ 交换迫使对角系数全相同。故稳定子为

$$
\left\{1+(\lambda\varepsilon+\mu\varepsilon^2)I_n:\ \lambda,\mu\in k\right\}.
$$

由轨道稳定子公式恰有 $q^{2n^2}/q^2=q^{2(n^2-1)}$ 个截面。每个给定截面的共轭元构成这个稳定子的一个陪集，故共轭元不唯一；特别地，$n=1$ 时截面只有一个，但仍有 $q^2$ 个固定它的共轭元。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5.** 由 Bézout 等式选 $\beta\in k[x]$，使 $\beta F'\equiv1\pmod F$。令 $u=-\beta(x)F(x)$ 于 $D$，则 $u$ 属于平方零理想 $I=(F)/(F^2)$，多项式逐项展开给

$$
F(x+u)=F(x)+F'(x)u=F(x)\bigl(1-\beta(x)F'(x)\bigr)=0
\quad\text{于 }D.
$$

所以把 $S$ 的 $\bar x$ 送到 $x+u$ 给出代数截面。任一截面必须送 $\bar x$ 到 $x+u'$，其中 $u'\in I$ 且 $F'(x)(u'-u)=0$。作用在 $I$ 上的 $F'(x)$ 可逆：其模 $F$ 的逆 $\beta$ 已足够，因为 $I^2=0$。于是 $u'=u$，截面唯一。这里的展开只用平方零与整数系数，不要求基域的特征为零。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1.** 在本例 $M\otimes_C Y=Y$，$Y$ 自动投射。给定的 $\theta$ 为单射，余核为 $k$，也投射。将 $X$ 分成前两个坐标和第三个坐标，前者和 $Y$ 一起给 $V(k^2)\cong (Te_C)^2$，后者给 $U(k)\cong Te_B$。故 $N\cong (Te_C)^2\oplus Te_B$。替换后的 $\theta$ 送第二个标准基向量到零，虽然 $X,Y$ 的维数完全未改，仍因不单射而非投射。这里分块维数不能代替粘合映射的秩。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2.** $V(Q)$ 投射。由命题 24.1 的态射条件，$V(Q)\to U(X)$ 的第二分量为零，第一分量也必须为零，因为源粘合映射是恒等。因此 Ext 长正合列先给

$$
\operatorname{Ext}^1_T(W(Q),U(X))
\cong\operatorname{Hom}_T(U(M\otimes_C Q),U(X))
\cong\operatorname{Hom}_B(M\otimes_C Q,X).
$$

对 $r\ge2$，用 $V(Q)$ 的高次 Ext 均为零，得

$$
\operatorname{Ext}^r_T(W(Q),U(X))
\cong\operatorname{Ext}_T^{r-1}(U(M\otimes_C Q),U(X))
\cong\operatorname{Ext}_B^{r-1}(M\otimes_C Q,X).
$$

两条映射来自同一个短正合列和 $U$ 的 Hom 比较，故关于 $X$ 自然。若 $M\otimes_CQ=0$，两处右边一起为零，正与 $W(Q)=V(Q)$ 投射吻合。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3.** $U(X)$ 有用 $U$ 施于 $X$ 的 $B$-投射分解得到的投射分解。对其中每项 $U(P)=(P,0,0)$，送往 $W(Y)=(0,Y,0)$ 的两个分量都必须为零，故整个计算 Ext 的上链复形为零。这也涵盖次数零。若 $B=C=M=k$ 且 $X=Y=k$，交换顺序后练习 24.2 给

$$
\operatorname{Ext}^1_T(W(k),U(k))
\cong\operatorname{Hom}_k(k,k)\cong k\ne0.
$$

两种顺序的差异来自右上角只把第二块送到第一块。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4.** 乘 $\varepsilon$ 在 $B$ 上的像与核都为 $(\varepsilon)$，所以

$$
\cdots\xrightarrow{\varepsilon}B\xrightarrow{\varepsilon}B\longrightarrow K\longrightarrow0
$$

是投射分解。应用 $\operatorname{Hom}_B(-,K)$ 后乘 $\varepsilon$ 全变成零，每个次数都有一份 $k$，故 $K$ 的投射维数无穷。通过 $U$ 的 Ext 比较，$\operatorname{pd}_T U(K)=\infty$。另一方面，$V(C)=Te_C$ 投射，非零，维数为零。在 $0\to U(B)\to V(C)\to W(C)\to0$ 中前两项均投射，故 $W(C)$ 的投射维数至多一。其粘合映射为 $B\to0$，不是单射，所以投射维数恰为一。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5.** 张量积按 $C$ 的两个正交坐标幂等元取分量，故 $M\otimes_C Q_1\cong S_2$、$M\otimes_C Q_2\cong S_1$。这两个模均非零，第一项有投射维数一，第二项投射。短正合列与维数移位给 $\operatorname{pd}_T W(Q_1)=2$、$\operatorname{pd}_T W(Q_2)=1$，后者的正性也可由零粘合映射不是单射直接看出。对二次 Ext，练习 24.2 给相应的 $\operatorname{Ext}^1_B(S_2,S_1)$、$\operatorname{Ext}^1_B(S_1,S_1)$。后者为零；前者用 $0\to P_1^2\to P_2\to S_2\to0$ 计算，其零次项 $\operatorname{Hom}_B(P_2,S_1)=0$（第二点幂等元在 $S_1$ 上为零），一次项 $\operatorname{Hom}_B(P_1^2,S_1)\cong k^2$。故所求维数分别为 $2$ 与 $0$。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**练习 25.1 解。** $\det(sA+tB)=(s+3t)^2$，故唯一坏方向为 $[-3:1]$。用 $A$ 识别后，$B-3\mathrm{Id}$ 是非零且平方为零的二阶算子，所以它给一条长度二的 Jordan 链，而不是两条长度一的链。该表示为 $\mathcal R_{3,2}$，不可分解。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**练习 25.2 解。** 组合 $A+B$ 为恒等，而 $\det(sA+tB)=st$ 并非零多项式，所以是正则。按两个坐标轴分开，第一处是 $(1,0)$，即 $\mathcal R_{0,1}$；第二处是 $(0,1)$，即 $\mathcal R_{\infty,1}$。它的两个坏方向分别为 $[0:1]$、$[1:0]$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**练习 25.3 解。** 原 $B=2\mathrm{Id}+N_3$，其中 $N_3^3=0$，故
$$
C^{-1}D=\mathrm{Id}-(3\mathrm{Id}+N_3)^{-1}
=\tfrac23\mathrm{Id}+\tfrac19 N_3-\tfrac1{27}N_3^2.
$$
减去标量后是 $N_3$ 乘一个可逆且可交换的因子，平方为 $N_3^2/81\ne0$，立方为零。因此它是一个特征值 $2/3$、长度三的 Jordan 块。这个参数是临时组合读数；原箭标签下仍是参数二。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**练习 25.4 解。** 取同样 $A=\mathrm{Id}_2$，两种 $B$ 分别取 $\lambda\mathrm{Id}_2$ 和 $J_2(\lambda)$。束行列式都为 $(s+\lambda t)^2$，但同构必须给 $B$ 与 $B'$ 的相似，因为 $A$ 都是恒等。而两者减去 $\lambda\mathrm{Id}$ 后的秩分别零和一，不能相似。这也分别是两条长度一的块与一条长度二的块。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**练习 25.5 解。** 每种组合 $(sA+tB)$ 的像都在第一条目标坐标轴内，故行列式恒零。将目标空间分成两个坐标轴，源空间全部与第一条轴配成 $(2,1)$ 的表示，第二条目标轴单独给 $S_2$。若 $(2,1)$ 块再作非平凡直和，因目标只有一维，其中一块的目标必为零。其非零源向量须同时在 $A,B$ 的核内，但两个线性泛函的共同核为零，故不能再分。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**练习 26.1 解。** 第一条箭为恒等，两个顶点的矩阵相同；第二条箭要求它与乘 $z$ 交换。$1$ 的像 $w$ 必满足 $z^2w=0$ 于 $\mathbb C[z]/(z^3)$，故 $w=\alpha z+\beta z^2$。$z$ 的像便是 $\alpha z^2$。因此全部矩阵为 $\begin{pmatrix}0&0\\\alpha&0\\\beta&\alpha\end{pmatrix}$，两个参数任意。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**练习 26.2 解。** 此时 $\mathcal D(f_1,f_2)=(f_1-f_2,\mu f_1-\lambda f_2)$。若都为零，则 $f_1=f_2$ 且 $(\mu-\lambda)f_1=0$，故核零。该映射是二维到二维，故也满射；也可以先由第一式解 $f_2$，再用非零系数 $\mu-\lambda$ 解 $f_1$。因此余核为零，所有扩张分裂。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**练习 26.3 解。** 改变拆法给 $(u,v)$ 加 $(f_1-f_2,\lambda(f_1-f_2))$，故 $v-\lambda u$ 不变。可选 $f_1-f_2=-u$ 先消掉第一箭的小块。第二箭此时为 $\begin{pmatrix}\lambda&v-\lambda u\\0&\lambda\end{pmatrix}$。若差为零则两箭都按分块对角，扩张分裂；若差非零，第二箭减去 $\lambda\mathrm{Id}$ 是非零二阶幂零 Jordan 块，中间同构于 $\mathcal R_{\lambda,2}$。不同非零差的中间表示可同构，但保持两端恒等的扩张类仍由该差区分。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**练习 26.4 解。** 自然商的核为 $(z^h)/(z^{h+k})$，以 $z^h$ 为生成元，同构于 $W=\mathbb C[z]/(z^k)$。令 $e=1$ 为商端生成元的提升，则 $z^he=z^h$ 在这项 $W$ 中等于生成元一，所以类是 $[1]\in W/z^h W$，并不为零，因为 $h,k\ge1$。另一方面，在中间模上 $z$ 的幂零指数为 $h+k$，若分裂则指数只有 $\max(h,k)$，也直接排除分裂。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**练习 26.5 解。** 取 $M=S_1,N=S_2$ 时，$M_1=N_2=\mathbb C$、$M_2=N_1=0$。式（26.2）的两个顶点 Hom 空间都为零，两个箭的空间各一维，所以 $\operatorname{Ext}^1(S_1,S_2)\cong\mathbb C^2$。倒过来 $M=S_2,N=S_1$，每个箭空间都是 $\operatorname{Hom}(0,0)=0$，故 $\operatorname{Ext}^1(S_2,S_1)=0$。扩张中会出现的非对角箭项从商端的源空间去子端的目标空间，恰随原来两条箭从 $1$ 指向 $2$。

</div>


## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

将 $V$ 写成 $\langle e_1,e_2\rangle\oplus\langle e_3\rangle$，在第一部分识别 $e_1=1,e_2=z$，两条箭就是 $\mathcal P_1$ 的两条箭。第二部分没有源，因而是 $S_2$，整个表示为 $\mathcal P_1\oplus S_2$。合并映射的像只到前两个方向，非满射，不在命题 27.1 的可逆范围内。若仍取核作公式 (27.2)，它看不见被漏掉的 $e_3$ 方向，故不能由商反射恢复整个表示。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

源的基为 $(1,z)$，目标基为 $(1,z,z^2)$。若 $u_1=a_0+a_1z$、$u_2=b_0+b_1z$，合并箭为 $a_0+(a_1+b_0)z+b_1z^2$。在核中必须 $a_0=b_1=0$、$a_1=-b_0$，故核由 $(-z,1)$ 张成。第一条反射箭 $p_2$ 将它送到 $1$，第二条 $-p_1$ 送到 $z$；新目标是旧源，正好以 $1,z$ 为基。于是得到 $\mathcal P_1$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

若此表示不可分解，其维数不是 $S_2$，故合并箭满射，可以用核反射。新维数为 $(2\cdot3-5,3)=(1,3)$，且等价保持不可分解。它也不是 $S_2$，于是它的合并箭还应满射。但合并箭的定义域维数为 $2\cdot1=2<3$，不可能满射，矛盾。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

商去的子空间由四元组 $(-x_1,-x_2,x_0,x_1)$ 构成。它恰是线性泛函 $(a,b,c,d)\mapsto a+d$ 的核：这些四元组均被泛函杀死，且三个参数形成单射，维数与核的三维相等。因而商可识别为 $k$。第一坐标嵌入送 $(u_0,u_1)$ 到 $(u_0,u_1,0,0)$，在商中得到 $u_0$；第二坐标嵌入送到 $(0,0,u_0,u_1)$，在商中得到 $u_1$。所以新箭对是 $(u_0,u_1)\mapsto u_0,u_1$，即 $\mathcal I_1$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

合并满射为 $(u_1,u_2)\mapsto u_1+Tu_2$，核自然写成 $\{(-Tu,u):u\in U\}$。在由第二坐标给出的核与 $U$ 的识别下，$p_2$ 成为 $I$，$-p_1$ 成为 $T$。因此反射后与原来的 $(I,T)$ 同构。它的维数差是零，维数公式也直接给 $(2\dim U-\dim U,\dim U)=(\dim U,\dim U)$，并没有非等维情形中的正数下降量。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

这两个端点简单模的直和使源、目标各是一维，但所有箭都是零；方阵束是 $1\times1$ 零矩阵，行列式恒零。两个多项式核都是 $k[t]$，均有非零常数，所以最小次数都为零。这个表示已经明确拆成两个非零端点简单模，不满足定理中的不可分解假设。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

方程的两行分别是 $x_0+t x_1=0$、$x_1+t x_2=0$。若末坐标为任意多项式 $q(t)$，则解恰是 $q(t)(t^2,-t,1)^\mathsf T$。因此 $(t^2,-t,1)^\mathsf T$ 生成右核；任取非零 $q$，第一坐标的次数恰为 $\deg q+2$，不会与其他坐标抵消。所以所有非零解的次数至少二，不存在次数至多一的非零解。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

用 (28.3) 并置 $b_{-1}=b_{-2}=0$，得到
$$
 m_0=1,\quad m_1=3-2=1,\quad
 m_2=5-2\cdot3+1=0,\quad m_3=8-2\cdot5+3=1.
$$
于是 $\mathcal I_0,\mathcal I_1,\mathcal I_3$ 各一份，没有 $\mathcal I_2$。任何 $\mathcal I_r$ 在 $r\ge4$ 时对这四个次数的空间都没有贡献，所以这些值不能排除更长的块。例如加入一个 $\mathcal I_4$ 不改变四个已知读数。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

两表示维数都为 $(3,3)$。在非零方向 $[s:t]$，$\mathcal P_r$ 的箭是乘非零多项式 $s+tz$，因此单射、秩 $r$；$\mathcal I_r$ 的箭是其转置，秩也为 $r$。两份束逐块相加的秩分别是 $1+1=2$ 与 $0+2=2$，故每个方向秩均相同且行列式为零。第一份束的右核最小次数为一（来自 $\mathcal I_1$），第二份为二（来自 $\mathcal I_2$）。常系数换基保持多项式核次数，因此两个表示不同构。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

右核只由 $\mathcal I_0$ 贡献，生成元次数零，所以 $d\ge0$ 时维数为 $d+1$。左核只由 $\mathcal P_1$ 贡献，生成元次数一，故维数为 $\max(0,d)$；正则块不贡献任何一侧的多项式核。矩形两块在任何非零方向的秩各为一与零。正则块的矩阵为 $sI+tJ_2(2)$，行列式 $(s+2t)^2$，一般秩二；当 $[s:t]=[-2:1]$ 时，它是非零标量乘长度二的幂零 Jordan 块，秩一。故一般方向整束秩三，唯有这个射影方向降为二，虽然整束作为四阶方阵的行列式一直为零。

</div>


## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

同态由次数不超过 $3-1=2$ 的多项式乘法给出，所以基是两端同时乘 $1,z,z^2$ 的三张映射。反向 $\mathcal P_3\to\mathcal P_1$ 要求乘数次数不超过 $1-3=-2$，故只能为零。两端维数为 $(3,4)$ 与 $(1,2)$，欧拉数为 $3\cdot1+4\cdot2-2\cdot3\cdot2=-1$。因此反向扩张空间的一维恰抵掉这个负数。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

在 $\mathcal I_1$ 中两箭分别投第一和第二坐标。把 $\mathcal P_2$ 的两个源像记为 $x_0=(a,b)$、$x_1=(c,d)$，则 (29.1) 只要求 $c=b$，第二端的三个基元依次映到 $a,b,d$。所以像串形如 $(a,b),(b,d)$，任取 $a,b,d$ 都成立，维数三。此方向两维数向量为 $(2,3)$ 与 $(2,1)$，欧拉数是 $4+3-4=3$，因此扩张维数是 $3-3=0$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

源 $\mathcal I_1$ 的两端维数为 $(2,1)$，靶 $\mathcal P_0$ 为 $(0,1)$。在 (29.3) 中变换截面的空间只有第二端同态 $v:k\to k$，维数一；交叉块空间是两份 $\operatorname{Hom}(k^2,k)$，维数四。箭投影为 $A(x,y)=x$、$B(x,y)=y$，靶没有第一端，所以截面改变量是 $(-vA,-vB)$。若二者都为零，$A$ 满射便强迫 $v=0$。因此商空间维数为 $4-1=3$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

无穷远块的箭为 $(N_2,I)$，其中 $N_2$ 幂零。式 (29.1) 成为 $N_2x_1=x_0$，故末像向量 $x_1$ 任取，得到二维同态空间。反方向由两个矩形族与正则的零同态结论得到 $\operatorname{Hom}(\mathcal R_{\infty,2},\mathcal P_2)=0$。欧拉式以 $(2,2)$ 到 $(2,3)$ 代入给 $4+6-12=-2$，所以反向扩张为二维。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

在两端，$\mathcal P_0$ 的维数为 $(0,1)$，$\mathcal I_0$ 为 $(1,0)$。截面变换空间在两个顶点都为零，两条交叉箭各是 $k\to k$ 的任意标量。故扩张类由 $(a,b)\in k^2$ 唯一决定，零向量给分裂。若只保留中项，其表示为 $(k,k;a,b)$，可独立换两个一维空间的基，对两条箭同时乘同一非零标量；反过来任何同构只能产生这类变换。故非零扩张的中项恰按射影参数 $[a:b]$ 分类，而作为两端已固定的扩张仍以实际向量分类。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

$\mathcal P_0,\mathcal P_1^{\oplus2},\mathcal P_2$ 的维数依次是 $(0,1),(2,4),(2,3)$。第一顶点的中项是两份常数，右箭 $(p,q)\mapsto p+zq$ 把两个标量送到线性多项式，显然是同构；第二顶点右箭则从两份线性多项式满射到二次多项式。要让整个序列分裂，须有一份箭图同态 $\mathcal P_2\to\mathcal P_1^{\oplus2}$ 作右逆，不是仅在第一顶点取矩阵的逆。由 (29.2)，这份同态空间为零，故序列不分裂。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

从 $\mathcal P_1$ 到 $\mathcal P_3$ 可乘次数至多二的多项式。将两分量取为分别乘 $1$ 与 $2z+z^2$，再与右箭 $(1,z)$ 复合，所得乘数是 $1+z(2z+z^2)=1+2z^2+z^3$。两分量都满足次数上限，因此给出所需的显式因子分解。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

在 $h=3$ 时，右箭第二分量是 $-z:Q_2\to Q_3$。选 $Q_2\to Q_2$ 的同态为乘 $-1$，再接此分量，就把 $1$ 送到 $z$，所求因子已给出。若只过 $Q_4$，需在 $Q_4$ 中找一个元 $\xi$，模 $z^3$ 为 $z$ 且被 $z^2$ 杀死。但所有此类提升为 $\xi=z+c z^3$，乘 $z^2$ 得 $z^3\ne0$ 于 $Q_4$，不可能。故这个例子确实需要第二分量来实现所述分解。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

此时中项第二分量为零，序列是 $0\to Q_1\xrightarrow{z}Q_2\xrightarrow{\pi_1}Q_1\to0$。一个右逆须把 $1$ 送到模 $z$ 为一的元；但 $Q_1$ 上 $z\cdot1=0$，所以该像必须由 $z$ 杀死。$Q_2$ 中由 $z$ 杀死的元素都是 $z$ 的倍数，模 $z$ 为零，故无右逆。若由 $Q_j$ 来且 $j\ge2$，把在 $Q_1$ 中的 $1$ 的像选其常数代表提升到 $Q_2$；该提升被 $z^j$ 杀掉，因此给 $Q_j\to Q_2$ 的同态，接 $\pi_1$ 即原来的来箭。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

对偶序列为 $0\to\mathcal I_2\to\mathcal I_1^{\oplus2}\to\mathcal I_0\to0$；维数向量依次为 $(3,2),(4,2),(1,0)$，可逐顶点核对。右逆应是一条 $\mathcal I_0\to\mathcal I_1^{\oplus2}$ 的非零同态；由 (29.2) 这空间维数为 $2(0-1+1)_+=0$，所以不存在。对偶将一条到 $\mathcal I_0$ 的非分裂来箭变成出自 $\mathcal P_0$ 的不分裂去箭。原序列的去箭因子分解经其左箭，取对偶后恰变成新序列经其右箭的来箭因子分解。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

由 (31.2)，群代数为 $k[t_1,t_2]/(t_1^3,t_2^3)$。由 (31.3)，层维数多项式为
$$
 (1+z+z^2)^2=1+2z+3z^2+2z^3+z^4.
$$
故零至四次层依次为 $1,2,3,2,1$，从五次起全零。最高次的唯一非零代表为 $t_1^2t_2^2$，所以根基幂零指数五。维数相加为九，等于群代数维数 $|P|=9$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

设 $t=g-1$。特征二下 $(g-1)^4=g^4-1=0$，同构为 $k[t]/(t^4)$，由维数知 $t^3\ne0$。根基各层零至三次均一维，幂零指数四。因 $g=1+t$，它的逆为 $1+t+t^2+t^3=g^3$，两者相乘为 $1+t^4=1$。又 $(1+t^2)^2=1+t^4=1$，故该元素以自身为逆。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

中心元 $z=r^2$ 阶二，商群中 $\bar r,\bar s$ 均阶二且交换，群阶为四，所以商为 $C_2\times C_2$。对特征二，定理 31.3 给该商群增广理想三次幂零。原群代数的增广理想因此满足 $I_P^3\subseteq(z-1)$。因 $z-1$ 居中心且其平方零，得 $I_P^6=0$。这是严格优于群阶界八的上界；此论证没有计算 $I_P^5$ 是否已为零，不能把六直接当成精确指数。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

群代数的标准基由各群元素组成，因此所有系数为一的 $u$ 非零。其增广是整数 $|P|$ 在 $k$ 中的像，因群非平凡、$p\mid|P|$ 而等于零。对每个 $h\in P$，左乘或右乘 $h$ 都只重排全部群元素，故 $hu=uh=u$，所以 $(h-1)u=u(h-1)=0$。群元素差 $h-1$ 张成增广理想，得 $I_Pu=uI_P=0$。特别地 $u\in I_P$ 给 $u^2=0$；也可以直接按 $u^2=|P|u$ 计算为零。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

写 $a=1+b$，$b\in I_P$。由推论 31.2，$a$ 为单位。设 $|P|=p^d$，定理 31.1 给 $b^{p^d}=0$。因 $1$ 与 $b$ 交换，在特征 $p$ 下反复用二项式公式得
$$
 a^{p^d}=(1+b)^{p^d}=1+b^{p^d}=1.
$$
故其乘法阶整除 $p^d=|P|$，必为 $p$ 的幂。此结论对任意特征 $p$ 的域成立，并不要求域本身是有限域。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

零次核维数为零，所以相邻核维数的增量为 $3,2,1,0$。这表示共有三条 Jordan 链，其中两条长度至少二、一条长度至少三、无长度至少四。因此恰有一条长度一、一条长度二、一条长度三，模为 $J_1\oplus J_2\oplus J_3$。总维数 $1+2+3=6$，且各块长度不超过群阶五。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

由 (32.1)，同态空间维数为 $\min(4,7)=4$。此时 $q-s=9-4=5$，投射分解交替乘 $t^4,t^5$，正次数 Ext 维数皆为 $\min(4,7,5,2)=2$。也可直接算第一 Ext 的核维数 $\min(7,5)=5$ 减去像维数 $\max(7-4,0)=3$，得二；第二 Ext 的核维数四减去像维数二，亦得二；第三与第一同形。这来自 syzygy 按 $J_4,J_5,J_4$ 的二步重复。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

从右向左（即由靠近 $J_2$ 的箭头起）四个乘法映射依次乘 $t^2,t^3,t^2,t^3$，相邻积 $t^5$ 为零。由 (32.3)，第一组所有正次 Ext 维数为 $\min(2,4,3,1)=1$，第二组为 $\min(2,5,3,0)=0$。直接看用 $\operatorname{Hom}(-,J_5)$ 得到的余链复形也可发现各步正次核恰为上一像：目标为长度五，乘二次的核为三次像，乘三次的核为二次像。零维结果出现在这个具体目标块上，而不是因为源 $J_2$ 投射（它并不投射）。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

在特征三，三与九均被 $p$ 整除，而四不被整除。应用 (32.5) 得
$$
 J_2\otimes J_3\simeq J_3\oplus J_3,\quad
 J_2\otimes J_4\simeq J_3\oplus J_5,\quad
 J_2\otimes J_9\simeq J_9\oplus J_9.
$$
三组总维数分别为六、八、十八，与 $2m$ 一致，且最大块长不超过群阶九。若忽略可整除分支，会把最后一个张量积错误地列出长度十块，不满足 $t^9=0$ 的群阶约束。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

特征二下 $w^2=u^2+v^2+u^2v^2=0$。在基 $1,u,v,uv$ 上，乘 $w$ 分别得到 $u+v+uv,\ uv,\ uv,\ 0$。前两个非零像彼此线性无关，故秩恰二、核维数二。平方零表示所有不可分解链长度最多二，而核维数二表示恰有两条链；总维数四使两条均长二。因此张量积为 $J_2\oplus J_2$，与 $p=2,m=2$ 的整除分支相符。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 普通同态由生成元像满足 $t^4v=0$，所以基为 $t^3,t^4,t^5,t^6$（在 $J_7$ 内）。因子分解子空间为 $t^{9-4}J_7=t^5J_7$，其基为 $t^5,t^6$。故稳定基为 $[t^3],[t^4]$，维数二，等于 $\min(4,7,5,2)$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** 对 $J_2\to J_5$，稳定指数范围为 $3\le i<5$；对 $J_5\to J_2$，范围为 $0\le j<2$，故两个给定态射类非零。复合 $gf$ 的生成元像是在 $J_2$ 内的 $t^3$，它已经为零。$fg$ 的生成元像是在 $J_5$ 内的 $t^3$，普通同态非零；但它属于 $t^{7-5}J_5=t^2J_5$，所以稳定类也为零。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** 对 $J_3$，稳定端代数为 $k[t]/(t^{\min(3,5)})=k[t]/(t^3)$。对 $J_6$，它为 $k[t]/(t^{\min(6,2)})=k[t]/(t^2)$。后一情形虽然普通端代数是六维，指数二至五的同态都因经投射模分解而在稳定商中消失。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** $M,N$ 的非投射块都是长度二、三各一个，所以稳定同构；$N'$ 的非投射块却是长度一、四各一个，与二者都不稳定同构。三者维数分别为 $15,5,15$，对五取模都等于零，故总维数模五根本无法区分这些模的稳定类型差异。这里只由定理33.3 所列的非投射块多重集才能正确判断。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** 生成元送至 $t^{q-s}$ 时像恰为 $(t^{q-s})$，所以商是 $A/(t^{q-s})=J_{q-s}$。因为 $A$ 内射，短正合列 $0\to J_s\to A\to J_{q-s}\to0$ 是一次内射嵌入及其余核。再将 $J_{q-s}$ 嵌入 $A$、像为 $(t^s)$，余核即 $J_s$。反复这两个步骤便形成向上的两步周期；当 $s=q-s$ 时同构类型实际一步就返回。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** $J_8=J_{q-1}$，定理34.3 给 $J_8\otimes J_4\simeq J_5\oplus A^{\oplus3}$。总维数 $5+3\cdot9=32$，等于 $8\cdot4$；消去自由块后稳定类型为 $J_5=\Omega(J_4)$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 由 $J_4^*\simeq J_4$，以及定理34.3（$q=5,s=4$），

$$
J_4\otimes_k J_4^*\simeq J_1\oplus A^{\oplus3}=k\oplus A^{\oplus3}.
$$

其维数 $1+3\cdot5=16$，与原张量一致。附加项都是投射，故恰满足端平凡定义。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** $J_2$ 的稳定端同态维数为 $\min(2,5)=2$，故非端平凡。$J_6\oplus A$ 只有长度 $q-1=6$ 的一个非投射块，故端平凡。$J_1\oplus J_1$ 有两个非投射块，稳定端同态维数至少二（实际上四），故非端平凡。$A$ 全为投射，稳定端同态维数零，也非端平凡。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** 由定理34.3，$J_3\otimes J_1\simeq J_3$、$J_3\otimes J_2\simeq J_2\oplus A$、$J_3\otimes A\simeq A^{\oplus3}$。张量保持有限直和，因此

$$
J_3\otimes M\simeq J_3\oplus J_2\oplus A^{\oplus4}.
$$

其维数为 $3+2+16=21=3(1+2+4)$。稳定上留下 $J_3\oplus J_2$，再次乘 $J_3$ 将块长分别切换到一和二，所以回到原稳定类型 $J_1\oplus J_2$；新出现的自由项不影响此结论。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 每个非投射块的恒等态射类非零，它们在稳定端同态的不同对角块中线性无关，故 $\dim_k\underline{\operatorname{End}}_A(M)\ge r$。由命题34.4，这等于 $\dim_k\underline{\operatorname{Hom}}_A(k,M\otimes M^*)$。上一章定理33.2 对 $s=1$ 给 $\dim\underline{\operatorname{Hom}}_A(k,J_l)=1$ 当 $l<q$，而 $l=q$ 时为零。因此按 $M\otimes M^*$ 的直和分解，该维数恰是其非投射块总数，故至少为 $r$。这个计数测试对每个长度 $1,\ldots,q-1$ 的块一律贡献一，并未区分块长，所以只能直接读取数量而不是长度。

</div>

## 第三十五章　Cartan 矩阵与 Euler 配对

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

在列模 $M=k^2$ 中，第一坐标直线稳定，其上只由第一个对角元作用，故是 $S_1$；商为 $S_2$。所以 $0\subset k(1,0)^{\mathsf T}\subset M$ 是一条合成列，$v(M)=(1,1)^{\mathsf T}$。事实上 $M\cong P_2$，可把矩阵的第二列看作这个模。

$P_1=S_1$ 无须再分解；$P_2\to S_2$ 的核为 $kE_{12}\cong P_1$，故 $0\to P_1\to P_2\to S_2\to0$ 是一步分解。第一行 Euler 数为 $(1,0)$，第二行为 $(-1,1)$。因而

$$
C E^{\mathsf T}=
\begin{pmatrix}1&1\\0&1\end{pmatrix}
\begin{pmatrix}1&-1\\0&1\end{pmatrix}=I_2.
$$

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

写两条箭为 $a:1\to2$ 和 $b:2\to3$。三个投射的道路基依次为 $(e_1,a,ba),(e_2,b),(e_3)$，从终点读取 $C$。发送生成元到 $a$ 把 $P_2$ 同构到 $JP_1$，因为像的两个基元是 $a,ba$；发送生成元到 $b$ 把 $P_3$ 同构到 $JP_2$。因此简单模的一步投射关系给出

$$
C=\begin{pmatrix}1&0&0\\1&1&0\\1&1&1\end{pmatrix},
\qquad
E=\begin{pmatrix}1&-1&0\\0&1&-1\\0&0&1\end{pmatrix}.
$$

对 $S_1$ 的分解只有 $P_1$ 和 $P_2$ 两项，且 $\operatorname{Hom}_A(P_1,S_3)=\operatorname{Hom}_A(P_2,S_3)=0$，所有正次 Ext 因而为零。$P_1$ 中终点为三的道路给的是一个简单因子，而不是一个向 $S_3$ 的非零模映射：向简单模的映射只取决于投射的顶。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

$P_1$ 的基为 $e_1,a,c$，故 $v(P_1)=(1,1,1,0)^{\mathsf T}$。覆盖 $P_1\to S_1$ 的核由 $a,c$ 张成；用 $P_2\oplus P_3$ 送生成元到这两个向量。$P_2$ 的 $b$ 与 $P_3$ 的 $d$ 分别送为 $ba,dc$，均为零，并各自独立张成一份 $P_4$。因而最小分解为

$$
0\to P_4^{\oplus 2}\to P_2\oplus P_3\to P_1\to S_1\to0.
$$

两处非平凡的投射项间微分都落在目标的根内，且前面给出的核检查保证正合。Euler 第一行是 $(1,-1,-1,2)$。它与交换菱形的第一行相差一个第四顶点的二次贡献。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

新代数照样用 $P_1$ 三个基元、$P_2$ 两个基元、$P_3$ 一个基元，只是 $P_1$ 的终点三基元从长度二的 $ba$ 换成了新添的单箭 $c:1\to3$。故 $C$ 与习题 35.2 相同。在无关系代数中，$\operatorname{Ext}^1_A(S_1,S_3)$ 与 $\operatorname{Ext}^2_A(S_1,S_3)$ 都为零。新代数里，$JP_1\cong S_2\oplus S_3$；它的投射覆盖 $P_2\oplus P_3$ 的核为 $JP_2\cong S_3=P_3$。最小投射分解的第零、第一、第二项分别为 $P_1,\ P_2\oplus P_3,\ P_3$。取到 $S_3$ 的同态后微分全零，所得一次与二次 Ext 均为一维。二者在交错和里抵消，解释了为什么相同的 Cartan 矩阵没有区分这两种逐次 Ext 数据。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

唯一顶点的幂等元是 $1$，唯一不可分解投射为 $A$，唯一简单模 $S=A/(x)$。因 $\dim_k A=2$，Cartan 矩阵为 $(2)$。若 $S$ 有有限分解，推论 35.2 会强制其整数行列式是 $1$ 或 $-1$，矛盾；即便 $k$ 的特征为二，矩阵尺寸仍是在整数上计数。另一方面，覆盖 $A\to S$ 的核为 $kx$，其中 $x$ 作用为零，所以核又同构于 $S$。反复取投射覆盖始终得到非零的同构核，最小分解不终止。

</div>

## 第三十六章　根平方为零时，回路如何进入 Cartan 行列式

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

沿圈的正方向，从 $j$ 出发在 $0,\ldots,h-1$ 步中恰有一个步数 $d$ 到达顶点 $i$。从起点每一步都只有一条箭可走，故当且仅当 $\ell=d+qh$、$q\ge0$ 时，存在唯一一条满足要求的长度 $\ell$ 的道路。命题 36.1 给出 Ext 维数在这些次数为一，其余为零。生成函数为

$$
\sum_{q\ge0}z^{d+qh}=\frac{z^d}{1-z^h}.
$$

唯一的非空互不交回路集合就是整个圈本身，权一，符号 $(-1)^{h-1}$。所以奇数 $h$ 时 $\det C=2$，偶数 $h$ 时 $\det C=0$；当 $h=1$，式子同样给所有非负次数各一维。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

采用终点作行、起点作列，得到 $B=\left(\begin{smallmatrix}0&b\\a&0\end{smallmatrix}\right)$。所以

$$
F(z)=\frac{1}{1-abz^2}
\begin{pmatrix}1&bz\\az&1\end{pmatrix},
\qquad
\det C=1-ab .
$$

直接将给出的分子矩阵乘 $I_2-zB$ 得 $(1-abz^2)I_2$，而分母的常数项为一，在 $\mathbb Z[[z]]$ 有逆，故这在整数形式级数矩阵环中是合法的。当 $a=b=1$ 时，$C$ 的两列都等于 $(1,1)^{\mathsf T}$，故秩一。$F(z)$ 的形式逆仍然良定义，但不能将它求值于 $z=-1$，因为此时分母为零且矩阵的对角分子是一。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

从一到二没有长度零的道路。长度 $\ell\ge1$ 时，必先用 $\ell-1$ 次自环，然后用最后一步去二；二是汇点，若早一步去二便无法再走。因此 $\operatorname{Ext}^\ell_A(S_1,S_2)$ 在 $\ell=0$ 为零，在每个 $\ell\ge1$ 都是一维。$B=\left(\begin{smallmatrix}1&0\\1&0\end{smallmatrix}\right)$，故 $C=\left(\begin{smallmatrix}2&0\\1&1\end{smallmatrix}\right)$，$\det C=2$。唯一的非空回路集合为顶点一的自环，也给出贡献一。$S_1$ 可循自环任意久，投射维数无穷；$S_2=P_2$ 已投射，投射维数为零。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

把顶点一的自环视为一类权二的长度一回路。其余简单回路只有 $1\to2\to1$（权二）与 $2\to3\to2$（权三）：一与三不直接相连，任何含一、三的回路都须重复经过二，不符合互异顶点的条件。两个长度二的回路共用二，自环与第一条共用一；只有自环与第二条可以同时选。故五类互不交集合贡献分别为 $1,2,-2,-3,2\cdot(-3)$，其和为 $-8$。另一方面

$$
C=\begin{pmatrix}3&1&0\\2&1&3\\0&1&1\end{pmatrix},
\qquad
\det C=3(1-3)-2=-8.
$$

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

每一步有两种自环可选，长度 $\ell$ 的道路有 $2^\ell$ 条，故 $\dim_k\operatorname{Ext}^\ell_A(S,S)=2^\ell$；次数零亦为一维。生成函数为 $1/(1-2z)$，它作为有理函数在 $z=-1$ 的值为 $1/3$，正是唯一 Cartan 条目三的倒数。可是前 $n+1$ 项的普通交错和为

$$
\sum_{\ell=0}^n (-2)^\ell=\frac{1-(-2)^{n+1}}3 .
$$

此式绝对值随 $n$ 无界，不能收敛到 $1/3$。有理值可读出逆矩阵，但没有把无限分解变成有限的 Euler 和。

</div>

## 第三十七章　把群作用放进代数，再用平均取一个角

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

四个基元可取 $1,\varepsilon,[s],\varepsilon[s]$，其中 $[s]^2=1,\ \varepsilon^2=0$。乘法规则还给 $[s]\varepsilon=-\varepsilon[s]$。因为特征不是二，$a+b\varepsilon$ 固定当且仅当 $b=0$；所以 $A^G=k$，由命题 37.2，$eBe=ke$。可以直接看到 $\varepsilon$ 的平均为零，故 $e\varepsilon e=0$。

取一维模，$\varepsilon$ 作用为零，$[s]$ 作用为负一。乘法关系确实成立，且平均 $e=(1+[s])/2$ 作用为零。非零模被 $e$ 消掉，故 $BeB$ 不可能包含单位，$e$ 不满。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

定义 $\Phi(a[g])=a u_g\otimes[g]$。乘积的像为

$$
\Phi\bigl(a u_g b u_g^{-1}[gh]\bigr)
=a u_g b u_g^{-1}u_{gh}\otimes[gh]
=a u_g b u_h\otimes[gh],
$$

与 $\Phi(a[g])\Phi(b[h])$ 相同；单位也映为单位。给定 $c\otimes[g]$，用 $c u_g^{-1}[g]$ 作逆像，两种复合在各基块上都是恒等，故为代数同构。这里用的是 $u_{gh}=u_g u_h$ 和各 $u_g$ 可逆，没有用群阶可除。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

按第 37.3 节，每项 $T_g^N f T_{g^{-1}}^M$ 仍是 $A$ 线性的，平均后还与所有 $T_h$ 相容，因此值域包含于 $\operatorname{Hom}_B(M,N)$。若 $f$ 已是 $B$ 线性，则每个共轭项都等于 $f$，所以平均在该子空间上是恒等；它因而是线性投影。若 $pf=\operatorname{id}_M$，计算 $pT_g^N f T_{g^{-1}}^M$ 时，要把 $p$ 从 $T_g^N$ 的左边移到相应的 $T_g^M$ 的右边，使用的正是 $pT_g^N=T_g^M p$。这个相容式保证每项在 $p$ 下都是恒等映射，故平均后仍是截面。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

增广映射 $\epsilon$ 送 $1,[s]$ 都为一。作为向量空间映射，可以送 $1\in k$ 到 $1\in kG$ 得截面。若有 $kG$ 线性截面，其在 $1\in k$ 上的像记为 $v$，必须满足 $[s]v=v$，因为目标 $k$ 用的是平凡作用。设 $v=a+b[s]$，方程要求 $a=b$，即 $v=a(1+[s])$。但特征二时 $\epsilon(v)=2a=0$，不能等于一。故两个模之间没有所求截面。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

由交换规则，
$$
\delta_x e\delta_x=\frac1{|G|}\sum_{g\in G}\delta_x\delta_{gx}[g].
$$
自由性使 $gx=x$ 恰在 $g=1$ 时发生；其余项的点幂等元乘积皆为零，所以 $\delta_x e\delta_x=\delta_x/|G|$。乘回可逆的 $|G|$，得每个 $\delta_x\in BeB$。对 $x\in X$ 求和给出单位，因而 $BeB=B$。

</div>

## 第三十八章　群在有限集合上的作用怎样拆成矩阵块

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

两点轨道稳定子平凡，所以四个像依次为 $E_{bb},E_{cc},E_{bc},E_{cb}$。$\delta_b[s]\delta_c[s]$ 的中间点匹配，乘积为 $\delta_b[s^2]=\delta_b[1]$，正对应 $E_{bc}E_{cb}=E_{bb}$。相反，$\delta_b[s]\delta_b[s]$ 的两个中间点是 $c$ 与 $b$，乘积为零，正对应 $E_{bc}E_{bc}=0$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

取基点 $1_G$，可令 $t_x=x$，稳定子平凡，逆公式是 $E_{xy}\mapsto\delta_x[xy^{-1}]$。若将它与 $\delta_z[zw^{-1}]$ 相乘，匹配条件为 $(xy^{-1})z=x$，即 $z=y$。条件失败就得零；条件成立时群标签变为 $(xy^{-1})(yw^{-1})=xw^{-1}$，所以乘积是 $\delta_x[xw^{-1}]$。这逐项对应矩阵单位的乘法。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

左侧向量空间的一组基为 $n|G|$ 个 $\delta_x[g]$；右侧矩阵块有 $n^2$ 个位置，各有 $|H|$ 个群基元，故维数为 $n^2|H|$，二者相等，因为 $|G|=n|H|$。

在 $M_n(kH)$ 中，角 $E_{11}M_n(kH)E_{11}\cong kH$ 是满的：所有对角矩阵单位都由 $E_{i1}E_{11}E_{1i}$ 得到，总和是单位。第八章的满角等价给出的逆函子将 $kH$ 模 $L$ 送到列模 $L^{\oplus n}$，矩阵的各项按原来的 $kH$ 作用乘列。等价保持单射、零对象和同构，所以保持并反映是否存在非零真子模；由此所有有限维简单模都由且仅由有限维简单 $kH$ 模得到，维数分别为 $n\dim_k L$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

若箭从 $y$ 到 $x$，原来在 $(x,y)$ 处的群标签为 $t_x^{-1}g t_y$，改选后变为
$$
(t_xr_x)^{-1}g(t_yr_y)=r_x^{-1}(t_x^{-1}g t_y)r_y .
$$
令 $R$ 对角线上第 $x$ 项为 $[r_x]$，所以 $R$ 可逆、逆对角元为 $[r_x^{-1}]$。矩阵 $R^{-1}MR$ 的 $(x,y)$ 项正是将原项左乘 $[r_x^{-1}]$、右乘 $[r_y]$。因此后一次同构是前一次同构再复合这一内自同构。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

作用传递，某一点的稳定子 $H$ 是由另两点的对换生成的二元群，故 $B\cong M_3(\mathbb Q H)$。若对换记为 $s$，写 $e_H=(1+[s])/2$，则平均元在该块的各位置均为 $e_H/3$。左、右乘合适的矩阵单位可将任意一个位置的 $e_H/3$ 抽到指定位置，再乘以三，得到该位置的 $e_H$。反过来，由于 $\mathbb Qe_H$ 是 $\mathbb QH$ 的双边理想，平均元生成的双边理想只能落在 $M_3(\mathbb Qe_H)$，所以两者相等。

代数映射 $\mathbb QH\to\mathbb Q$，$[s]\mapsto -1$，是满射，核为 $\mathbb Q(1+[s])=\mathbb Qe_H$。逐项应用该映射给 $M_3(\mathbb QH)\to M_3(\mathbb Q)$ 的满射，核为 $M_3(\mathbb Qe_H)$，所以所求商就是 $M_3(\mathbb Q)$。

</div>

## 第三十九章　部分双射的代数与秩分块

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

秩 $r$ 的变换可先选定义域与像集，各有 $\binom3r$ 种选法，再选 $r!$ 个双射之一。因此四种秩的数量依次为 $1,9,18,6$，总维数 $34$。代数分解是 $k\times M_3(k)\times M_3(kS_2)\times kS_3$。四个矩阵大小依次为 $1,3,3,1$；相应的群代数维数依次为 $1,1,2,6$。例如秩二的因子并不是六阶矩阵：它是三阶的矩阵，每个位置的系数有两维，合计 $3^2\cdot2=18$ 维。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

因为 $[0_X]$ 和任意变换相乘仍是 $[0_X]$，展开后得到 $[u_{ab}u_{cd}]-[0_X]$。若 $b=c$，复合把 $d$ 送到 $a$，得到 $[u_{ad}]-[0_X]$；若 $b\ne c$，复合就是空变换，整个差为零。故令 $F_{ab}=[u_{ab}]-[0_X]$，便有 $F_{ab}F_{cd}=\delta_{bc}F_{ad}$，与行 $a$、列 $b$ 的普通矩阵单位一致。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

按分块同构，$p_r$ 是第 $r$ 个因子的单位、其余因子为零，所以居中、幂等、两两相乘为零，且总和是整个直积的单位。展开 $\lfloor 1_U\rfloor$ 时，仅 $W\subseteq U$ 才贡献 $[1_W]$，其系数为 $(-1)^{r-|W|}$；含 $W$ 的 $r$ 元 $U$ 有 $\binom{n-|W|}{r-|W|}$ 个。因此所求系数为 $(-1)^{r-|W|}\binom{n-|W|}{r-|W|}$。值在 $k$ 中读取。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

部分复合的秩不超过两个因子的各自秩。从左或右乘任意普通基向量，都不会把秩不超过 $r$ 的向量送出 $J_r$，故 $J_r$ 为双边理想。限制的秩只会变小；由正、逆变换均由限制给出，$J_r$ 也由秩不超过 $r$ 的 $\lfloor s\rfloor$ 张成。因此它的直积分量为 $0$ 至 $r$ 各秩的完整因子，商 $J_r/J_{r-1}$ 只剩 $M_{\binom nr}(kS_r)$。$r=0$ 时 $J_0=k[0_X]$、$J_{-1}=0$，商是以 $[0_X]$ 为单位的一维代数 $k$。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

$t(1)=3,t(2)=1$ 都在 $D_s$ 内，$t(4)=2$ 不在，故 $st$ 仅有 $1\mapsto4,2\mapsto2$。于是 $[s][t]=[st]$。但 $D_s=\{1,3\}$ 不等于 $R_t=\{1,2,3\}$，新基乘法给 $\lfloor s\rfloor\lfloor t\rfloor=0$。另一方面，$\lfloor st\rfloor$ 是 $[st]$ 减去上述两个秩一限制再加回 $[0_X]$，其 $[st]$ 项系数为一，不是零。普通复合能完全用到 $s$ 的定义域，只意味着 $D_s\subseteq R_t$；接不上的是 $t$ 剩下的一个像，不满足两集合相等。

</div>

## 第四十章　部分双射怎样作用在子集与置换模上

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

链 $4\to5$ 不进入固定子集，两条循环长度为 $2,1$。平凡迹生成式是 $(1+z^2)(1+z)$，符号迹生成式是 $(1-z^2)(1+z)$。定义域大小为四，所以 $r=2,3,4$ 的线性秩依次为 $\binom42=6,\binom43=4,\binom44=1$。其平凡迹依次为 $1,1,0$，符号迹依次为 $-1,-1,0$。特别是秩四的作用并不是零，但没有一个四元子集保持原状，所以两个迹都为零。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

对 $U=\{u_1<\cdots<u_r\}$，把 $W_U$ 的标准向量送到 $e_{u_1}\wedge\cdots\wedge e_{u_r}$。这两边都是由 $r$ 元子集索引的基，映射可逆。若 $U$ 遇到定义域以外的点，外幂乘积含零因子；否则所得向量把 $s(u_1),\ldots,s(u_r)$ 的次序重排成递增，产生的符号正是局部置换的符号。于是映射逐基向量保持作用。零次外幂为 $k$，对应空子集的恒等作用。

在外幂矩阵中，子集 $U$ 对应的对角元为 $P_s$ 在行列同为 $U$ 上的主子式，因为外积展开的系数由排列交替求和给出。将 $\det(I+zP_s)$ 对列做多线性展开，选了 $zP_s$ 的列集为 $U$ 时，其余列为相应单位向量，只留下同一主子式乘 $z^{|U|}$。因此 $z^r$ 的系数是所有 $r$ 阶主子式之和，即 $\operatorname{tr}(\bigwedge^rP_s)$，从而等于所要求的迹生成式。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

恰好选取三个点的循环并有两种：只选三循环，或同时选长度一与二的循环。平凡迹为 $2$。三循环的符号为 $+1$，一循环和二循环的乘积符号为 $-1$，所以符号迹为 $0$。

在同一个八点集上，取循环 $(1),(2\,3),(4\,5\,6)$。一个例子让 $7,8$ 都没有像，另一个再加 $7\mapsto8$，仍不定义 $8$ 的像。两者循环完全相同，定义域却分别有六、七点。因此在秩三平凡模（或符号模）上线性秩分别为 $\binom63=20$ 与 $\binom73=35$，两个迹各自不变。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

当特征为零或大于 $n$ 时，每个 $r!$ 在 $k$ 中均可逆。在任意 $kS_r$ 模中，若 $L$ 为子模，先取一个线性投影 $\pi$ 到 $L$；将 $g\pi g^{-1}$ 对 $g\in S_r$ 平均，得到保持 $L$ 上恒等、像仍在 $L$ 内的等变投影。这表明每个 $kS_r$ 半单；矩阵因子也半单，因为第 40.2 节的矩阵单位分解将子模及补模逐副本搬运。有限个半单因子的直积仍半单。

反之，若特征为素数 $p\le n$，取 $r=p$，则 $r!=0$ 于 $k$。设增广映射 $\varepsilon:kS_r\to k$ 把每个群基向量送到一，右边是平凡左模。若有模分裂，$1$ 必送到左乘所有群元都固定的元素 $w$，并满足 $\varepsilon(w)=1$。左乘在群元素上正则传递，$w$ 的所有系数必须相等，所以 $w$ 是 $\sum_{g\in S_r}[g]$ 的标量倍数；其增广恒为 $0$，矛盾。故 $kS_r$ 不半单，它的矩阵因子同样不半单，于是全代数不半单。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

由秩公式，$d_j=|D_{s^j}|$。每个循环上的点对所有 $j$ 都在此定义域内，贡献正常数。含 $L$ 个顶点的链可走 $j$ 步的起点数为 $\max(L-j,0)$；$j=0$ 时这也包括链的末端。常数的二阶差为零。对每个 $L$ 单算，若 $L\le j$ 三项均为零；若 $L=j+1$ 得 $1-0+0=1$；若 $L\ge j+2$，三项等差（末项可为零），差为零。因此整个二阶差正数出 $L=j+1$ 的链。迹生成式只看到循环，添加或重组链不改变它；上一题两个部分双射已经给出同迹而异秩的例子。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

四个对角基元与六个严格可比基元给 $\dim A=10,\ \dim J=6$。从 $i$ 到 $j$ 的最长严格链有 $j-i$ 条边；$J^2$ 的基是 $e_{13},e_{14},e_{24}$，$J^3$ 的基是 $e_{14}$，$J^4=0$，故维数为 $3,1,0$。$P_i$ 的基是 $e_{ii},e_{i,i+1},\ldots,e_{i4}$，维数依次为 $4,3,2,1$。任意两个可比较点之间恰有一条盖边道路，于是道路满射没有任何平行道路差，也就是同构。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

从 $x$ 出发可严格到达 $a,b,c,y$；从 $a$ 出发到达 $b,y$；从 $b,c$ 各只到达 $y$。所以 $\dim J=8$。能插入一个中间点的端点对只有 $(x,b),(a,y),(x,y)$，得 $\dim J^2=3$；能插入两个的只有 $(x,y)$，得 $\dim J^3=1$；没有长四的严格链，故 $J^4=0$。只有从 $x$ 到 $y$ 的道路有两个选择，关系是 $(x\to a\to b\to y)-(x\to c\to y)$。两条道路分别有三条、两条盖边，因而在所有盖边均为一次的道路分次下，这个关系并不齐次。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

有 $q+2$ 个对角基元、$2q$ 个盖边基元和一个额外基元 $e_{xy}$，故 $\dim A=3q+3$。$J^2$ 仅由 $e_{xy}$ 张成，$J/J^2$ 由 $2q$ 个盖边的像构成一组基。将经过 $z_i$ 的道路记为 $p_i$。只有从 $x$ 到 $y$ 的端点块有多条道路，该块的核是 $\sum_i c_i=0$ 的系数空间，恰有基 $p_i-p_q$（$1\le i<q$）：任取一组系数和为零的项，用前 $q-1$ 个系数直接展开即可，且这些差线性独立。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

同端点的关系只有 $x\to z_i\to y$ 的复合必须彼此相同，故充要条件是所有 $a_i b_i$ 都等于某个 $c\in k$；$e_{xy}$ 的映射必赋 $c$。如果所有 $a_i,b_i$ 非零，则 $c\ne0$。在 $x$ 点取非零向量 $v$，令 $z_i$ 点基为 $a_i v$（即 $v$ 经过该箭的像），$y$ 点基为 $c v$（经整个路径的像）。这样每条边都把所选基元送到所选基元，正好得到 $P_x$ 的图式。若某条边的标量为零，该边在任何基下仍为零，就无法与全部边为非零的 $P_x$ 同构。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

若 $y=u$，则 $e_{xy}e_{uv}=e_{xv}$ 的像为 $e'_{vx}$；反序乘积为 $e'_{vu}e'_{yx}=e'_{vx}$。若 $y\ne u$，两边同时为零。每个反序区间恰是一个原区间翻转而来，所以该映射双射并反转乘法。盖边 $x\lessdot y$ 变为 $y\lessdot_{\mathrm{op}}x$，反转一条严格链留住边数，因此 $\ell_{P^{\mathrm{op}}}(y,x)=\ell_P(x,y)$，根基幂和各层均按翻转后的端点对应。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

每个 $x<z_i$ 是盖边，故 $\operatorname{Ext}^1(S_x,S_{z_i})=k$。开区间 $(x,y)$ 是 $q$ 个孤立点，增广上链的常数对角嵌入 $k\to k^q$ 给 $\widetilde H^0=k^{q-1}$，其余次数为零；故到 $S_y$ 仅二次有 $k^{q-1}$。到 $S_x$ 的正次全为零。

显式分解为
$$
0\longrightarrow P_y^{\oplus(q-1)}
\longrightarrow \bigoplus_{i=1}^q P_{z_i}
\longrightarrow P_x\longrightarrow S_x\longrightarrow0.
$$
中间映射在第 $i$ 个直和分量左乘 $e_{x,z_i}$。它在各 $z_i$ 点满射，在 $y$ 点是求和 $k^q\to k$，在 $x$ 点没有源；故其像恰是 $P_x\to S_x$ 的核。它自己的核只在 $y$ 点非零，基可取第 $i$ 个分量减第 $q$ 个分量（$i<q$），这就给出左侧映射和正合性。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

顶点是三个单元素子集与三个双元素子集，边只有它们之间的包含。按 $1,12,2,23,3,13,1$ 可走完整个六环，且无额外边。因图连通且有一个独立环，增广上同调只有 $\widetilde H^1=k$，故从空集到全集只有三次 Ext，维数一。若端点差集大小为一，开区间为空，只有一次 Ext 为 $k$。若差集大小为二，开区间为两个不可比的中间子集，只有 $\widetilde H^0=k$，即只有二次 Ext 为 $k$。这些区间都与在差集上选真非空子集的偏序同构，因为可从每个中间集合去掉固定的下端点。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

次数一来自五条盖边：$(x,a),(a,b),(b,y),(x,c),(c,y)$，每对为一维。余下的严格可比对只有 $(x,b),(a,y),(x,y)$。前两者开区间各仅一个点，增广上同调为零；最后一对是边加孤立点，惟有 $\widetilde H^0$ 一维，所以 $\operatorname{Ext}^2(S_x,S_y)=k$。不存在其他正次群。$e_{xy}$ 位于根基第三层，因为两条路径中较长者有三条边；这对端点的最高非零 Ext 次数却是二，且 Mobius 值等于 $(-1)^2\cdot1=1$。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

开区间的序复形正是图 $F$，因为每条非平凡链恰是一条从 $U$ 到 $V$ 的边，且没有更长的链。图上零次闭上链是在每个分支上为常数的函数，模掉全局常数后维数为 $c-1$。零次上链维数为 $a$，其微分核维数为 $c$，故像秩为 $a-c$。由于没有二维单纯形，一次上同调就是 $k^b$ 模掉这个像，维数 $b-a+c$。对应的两次 Ext 维数依次是 $c-1$ 与 $b-a+c$，其他次数为零（端点间有中间点）。选一个四环与一条边的不交并，$a=6,b=5,c=2$，便各有一个二次、三次扩张，Euler 值是 $1-1=0$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

每个 $z$ 满足 $x<z<y$ 时，都可分别从 $x$ 走盖边道路到 $z$、再从 $z$ 走到 $y$；接起来是穿过 $z$ 的盖边道路。由唯一性，所有 $z$ 都在同一条链上。开区间空时只贡献次数一；非空时有最大元，序复形是锥，所有增广上同调为零；对 $n\ge2$ 都没有贡献。另一方面，唯一道路意味着没有平行道路差，于是关联代数就是盖边箭图的道路代数。对该道路代数，从 $x$ 出发的非平凡道路按第一条箭分成互不重叠的基，沿每条箭 $x\to z$ 左乘嵌入 $P_z$，这些像的直和便是 $P_x\to S_x$ 的核。因此每个简单模的投射分解至多一步，也给出相同的高次消失。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

若 $y$ 盖住 $x$，开区间为空、秩差为一，只有 $\operatorname{Ext}^{1,1}(S_x,S_y)\cong k$。若 $x<y$ 之间还有点，则开区间是一条非空链，其序复形是一个单纯形，所以约化上同调全消失。其余正次无贡献；零次仅在 $x=y,j=0$ 为 $k$。故所有群都在对角上，关联代数为 Koszul。对非最大点 $x$，记其紧后点为 $y$，则
$$
0\longrightarrow P_y(-1)\xrightarrow{\,e_{xy}\cdot-\,}
P_x\longrightarrow S_x\longrightarrow0 .
$$
$P_x\to S_x$ 的核在每个不小于 $y$ 的端点有一维，恰由左乘 $e_{xy}$ 的像给出；其他端点均为零，因此列正合且线性。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

开区间的序复形是 $q$ 个孤立点。增广零次上链为 $k^q$，常数函数的一维对应前一次数的像，所以惟有 $\widetilde H^0$ 的维数是 $q-1$；若 $q=1$ 则也为零。两端的秩差为二，因此恰有 $\operatorname{Ext}^{2,2}(S_{\min},S_{\max})\cong k^{q-1}$，其余次数均无贡献。其他严格可比对全是盖边，仅有 $\operatorname{Ext}^{1,1}$。故不论 $q$ 大小，这个关联代数均为 Koszul。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

六条盖边 $(x,a),(a,b),(b,y),(x,c),(c,d),(d,y)$ 各给一个一维 $(1,1)$ 群。跳两级的可比对 $(x,b),(a,y),(x,d),(c,y)$ 的开区间各只有一个点，约化上同调为零。端点对 $(x,y)$ 的开区间有两条分离的边，因此唯一非零的正次群为一维 $(2,3)$。全图没有其他可比对。两条平行道路只在从 $x$ 到 $y$ 时出现，且长度均为三，它们之差是路径核的一条非零关系。长度二的道路没有同端点的另一条，因而没有任何非零的二次关系能产生这条三次关系。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

乘积偏序的区间是两个坐标的区间配对；区间基元的乘法逐坐标相乘，故其关联代数是两关联代数在 $k$ 上的张量积。乘积中的点简单模也是对应两份点简单模的张量积。取第一题的线性分解（最大点只需零次项），张量为总复形。各项是两个有限投射模的张量，作为相应自由模的直和因子仍投射；域上张量的同调为两份同调的张量，所以只剩零次的目标简单模。总次数 $n$ 的每项来自 $i+j=n$，生成元内部次数也正好 $i+j$，故分解线性。对各个点取直和，就得到零次半单代数的线性分解。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

若 $x<y$ 的秩差为 $d$，只可能有 $\operatorname{Ext}^{d,d}$，所以从 Euler 等式得到
$$
\dim\operatorname{Ext}^{d,d}(S_x,S_y)=(-1)^d\mu(x,y).
$$
等式右侧必须非负；也可能为零。布尔格从 $\varnothing$ 到任一大小为 $d$ 的子集有一份 $(d,d)$，其余不在同一目标点的分量不贡献给这一个群。因此在从 $S_{\varnothing}$ 开始的极小分解中，第 $d$ 项有 $\binom{3}{d}$ 个不可分解投射直和项，恰为这些不同的目标 $P_U(-d)$。$d=0,1,2,3$ 时依次为 $1,3,3,1$，更高项为空。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

零次四个点的恒等幂等元给维数四。一次箭头为从 $\varnothing$ 到各单点的两条，以及从各单点到 $\{1,2\}$ 的两条，合计维数四。二次只从 $\varnothing$ 到 $\{1,2\}$ 有一份，可取 $\xi_{\{1\},2}\xi_{\varnothing,1}$ 为基，其余同端点道路为它的负：
$$
\xi_{\{1\},2}\xi_{\varnothing,1}
+\xi_{\{2\},1}\xi_{\varnothing,2}=0.
$$
没有更高次。这里左右各是一条非零复合，而非把两条道路分别杀掉。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

把顺序 $(1,2,3)$ 变为 $(3,2,1)$ 要作奇数次相邻换位，例如三次。每交换两个相邻的添点步骤，就在相应方格用一次 (44.3)，带来一个负号。故反序复合为 $-\xi$，且不为零，因为两条都是相应端点间一维 Ext 的生成元。特征二时 $-\xi=\xi$，但它仍是非零生成元。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

记 $N_U(i)=|\{a\in U:a<i\}|$。先添 $i$ 再添 $j$ 的新系数是 $(-1)^{N_U(i)+N_U(j)+\mathbf1_{i<j}}$；反过来则是 $(-1)^{N_U(i)+N_U(j)+\mathbf1_{j<i}}$。当 $i\ne j$ 时，两系数相差一负号，恰抵消原来 $\xi$ 的负号，所以新方格交换。这没有改变代数，只是给每条一次箭头重新选了基元。定理 44.2 的反交换符号指的是按分次张量选定的 $\xi$，不是说在任何重标之下都不可去掉符号。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

每个可比对 $U\subseteq V$ 给一份次数 $|V\setminus U|$ 的生成元。一个坐标可能同时不在两者、同时在两者，或只在上端，三种选择的权分别为 $1,1,t$。各坐标独立，故多项式为 $(2+t)^n$。对 $B_4$，次数二系数为 $\binom42 2^2=24$；将 $t=1$ 代入得总代数维数 $3^4=81$。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

从 $(1,3,4)$ 先交换后两位给 $(1,4,3)$，再交换前两位给 $(4,1,3)$，恰两次方格改路，符号为正，所以两条复合相同且非零。例如 $\xi_{\{1\},2}\xi_{\varnothing,3}$ 中，右箭的终点是 $\{3\}$，左箭的起点是 $\{1\}$，乘积由于中间幂等元正交而为零。方格关系则比较两条端点各自接得上的路径，二者都是非零类，没有把接不上的路径误判为负号。

</div>


## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

以 $\epsilon=(0,1^*)$ 表示唯一的对偶基元，则 $(1,0)$ 是单位，$\epsilon^2=0$。故 $T(k)\simeq k[\epsilon]/(\epsilon^2)$，根是 $(\epsilon)$，配对按 $1,\epsilon$ 排列为 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$。$k\times k$ 没有非零幂零元，而此处 $\epsilon\ne0$，故不可能同构。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

两个顶点由 $E_{11},E_{22}$ 给出，非对角的旧角块只有 $e_2Ae_1=kE_{21}$。故

$$
 C(A)=\begin{pmatrix}1&0\\1&1\end{pmatrix},
 \qquad C(T(A))=\begin{pmatrix}2&1\\1&2\end{pmatrix}.
$$

两个不可分解投射都为三维。第 $i$ 个的顶与底均为 $S_i$：顶来自半单商的相应坐标，底由在 $E_{ii}$ 取一、另两个矩阵单位取零的泛函张成。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

令 $\ell$ 提取 $x^{r-1}$ 的系数。该对称乘法配对把 $a\in A$ 送为 $\Theta(a)(b)=\ell(ba)$，是双模同构 $A\to DA$：对偶两侧乘法与 $A$ 的对应乘法相同。故 $a+bt$ 映到 $(a,\Theta(b))$，其中 $t^2=0$，给出代数同构。根对应 $(x,t)$，最高仍非零的总次数为 $r$，由 $x^{r-1}t$ 担当；更高次数不是超过 $x$ 的上限，就是含两个 $t$。因此根首次为零的是第 $r+1$ 次幂。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

取 $F\mapsto(m\mapsto F(m)(1))$。给线性泛函 $\psi\in DM$，反向定义 $F_\psi(m)(b)=\psi(bm)$。对 $c\in B$，$F_\psi(cm)(b)=\psi(bcm)=(cF_\psi(m))(b)$，所以得到左模同态。两个构造互逆，因为 $F(bm)(1)=F(m)(b)$。域上的对偶是正合反变函子，故 $DB$ 作为左模内射。对称配对给 $B\simeq DB$，从而有限自由模及其直和项都内射，特别是有限维投射模。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

在一条有限投射分解中，最左端的投射模也是内射模，所以它进入下一项的单射分裂。去掉这一段后，所得商是投射直和项，分解因此缩短。重复此步，最终得到原模投射。另一方面，$0\oplus DA$ 是 $T(A)$ 的非零幂零理想，故代数不半单；不可能所有简单模都投射，否则有限合成列逐次分裂，连正则模也会半单。于是至少有一个非投射简单模，其投射维数由前一结论必为无穷。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

极大道路是 $ba$、$dc$，从 $1$ 到 $4$，故新增两条不同的 $4\to1$ 箭。$(ba)^* b$ 在 $x$ 上取 $(ba)^*(bx)$，只有 $x=a$ 才给一，故为 $a^*$。但任何 $bx$ 的最后一箭都是 $b$，不可能为 $dc$，所以 $(dc)^*b=0$。这证明两条新增箭不能合并。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

二次关系由本章的泛函计算得到。每条长度三道路或者含至少两个回返箭，乘积为零，或者恰含一个回返箭、两条旧箭。后一种若非零，将要求一条至少含两条旧箭的原道路；但分岔图没有长度二的原道路，所以也为零。商代数至多剩三顶点、四箭和三个二次回路，共十个基元；这些关系都在平凡扩张中成立，而由回返箭构造有满射到维数 $2\cdot5=10$ 的扩张，故满射为同构。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

有 $(\beta b)(x)=\beta(bx)$、$(a\beta)(x)=\beta(xa)$、$(\beta ba)(x)=\beta(bax)$，分别只在 $x=a,b,e_1$ 时为一，故三项为 $a^*,b^*,e_1^*$。其端点方向依次是 $2\to1$、$3\to2$、$1\to1$，恰与原道路的起终点交换。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

用截断 $n$ 圈表示，$R^m$ 的基由长度从 $m$ 到 $n$ 的道路组成；每个长度有 $n$ 个起点。所以 $\dim R^m=n(n-m+1)$ 对 $0\le m\le n+1$ 成立，其中 $R^0=T(A)$；$m>n+1$ 时也是零。由于长度 $n$ 仍有一圈，根的幂零指数为 $n+1$。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

极大道路是 $1\to2$ 和 $e_3$，分别补 $2\to1$ 和顶点 $3$ 上的一条环。全代数按两个分量分成两个代数的直积：连接两个分量的旧乘积与双模作用都为零。前一分量是有向二圈截到长度三，维数 $2\cdot3=6$；后一分量是单环截到长度二，维数二，总维数八。因为 $e_3$ 两端都不可延，其对偶未落入 $J(DA)+(DA)J$，因此是必须添的新环。

</div>


## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

对矩阵单位 $E_{ij}$，有

$$
 E_{ab}E_{ij}E_{cd}=\delta_{b i}\delta_{j c}E_{ad}.
$$

因此相应算子恰把一个基向量 $E_{bc}$ 送到 $E_{ad}$，其余基向量全送零。遍历四个下标即得到 $\operatorname{End}_k(M_n(k))$ 的一组矩阵单位，所以包络映射将一组基送到一组基。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

对 $(x,y)$，两侧乘法的复合仍是坐标逐个乘标量，无法把第一坐标送到第二坐标。反之任意对角算子已经可由一次左乘得到，所以像的维数为二；$\operatorname{End}_k(k^2)$ 的维数为四，映射不可能是同构。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

$\mathbb C$ 是域，故作为实代数是单的，但中心整个等于 $\mathbb C$，大于 $\mathbb R$，所以不是中心单。两侧乘法因可交换而只得到复乘法 $x\mapsto zx$；这些实线性算子形成二维空间，而全部实线性算子是四维。例如复共轭不是某个固定复数的乘法。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

每个非零实四元数 $q$ 都以 $\overline q/(q\overline q)$ 为逆，故是除环，因而单。若 $a+bi+cj+dk$ 同时与 $i,j$ 交换，由 $ij=-ji$ 得 $b=c=d=0$，中心为 $\mathbb R$。包络判据给 $\mathbb H\otimes_{\mathbb R}\mathbb H^{\mathrm{op}}\simeq \operatorname{End}_{\mathbb R}(\mathbb H)\simeq M_4(\mathbb R)$。$\mathbb C$ 是实数域的代数闭包，扩张后为全矩阵代数，复维数四，所以 $\mathbb H\otimes_{\mathbb R}\mathbb C\simeq M_2(\mathbb C)$。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

两边都是中心单，故次数为维数的正平方根。张量积的维数是两个因子维数的乘积，取正平方根给次数相乘。由于 $\deg\mathbb H=2$、$\deg M_3(\mathbb R)=3$，所求次数为六。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

对 $A=B=M_n(k)$，标准嵌入取恒等，另一嵌入取给定自同构，Skolem–Noether 定理给所需可逆矩阵。若由 $u,v$ 共轭得到同一映射，则 $v^{-1}u$ 与所有矩阵交换，故它是非零标量矩阵。反之乘上这样的标量不改共轭。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

$B$ 在 $k^2\otimes k^3$ 上只作用于第一个因子，中心化子为 $I_2\otimes M_3(k)$；对掉两个因子的角色，再得中心化子的中心化子为 $M_2(k)\otimes I_3=B$。两个因子的维数分别为四、九，乘积三十六，正是 $M_6(k)$ 的维数。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

若为含幺嵌入，$k^3$ 可拆成 $E_{11}$ 和 $E_{22}$ 的像，且 $E_{12},E_{21}$ 给这两块间的互逆同构。两块同维，故总维数为偶数，不能是三。若不保持单位，把 $2\times2$ 矩阵放到 $3\times3$ 矩阵左上角、其余填零，即得嵌入；原单位只映到秩二投影，而不是全空间单位，所以前一分拆论证不适用。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

与 $\operatorname{diag}(1,0,0)$ 交换迫使保持第一个坐标和剩余两坐标，而 $B$ 在各块上作标量，没有再加限制。故中心化子是 $k\oplus M_2(k)$ 的块对角代数，维数五。$B$ 的维数为二，张量域空间维数十，目标维数九，且像始终块对角，故不是同构。失败的是 $B$ 的中心单假设：$B\simeq k\times k$，既不单也没有标量中心。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

令 $T$ 与所有左乘交换，则 $T(x)=xT(1)$，所以 $T$ 恰是某个右乘。右乘按复合的次序与四元数乘法相反，故中心化子同构于 $\mathbb H^{\mathrm{op}}$。两个代数 $\mathbb H$ 与 $M_4(\mathbb R)$ 都是中心单，新的含幺嵌入和左乘嵌入可用 Skolem–Noether 比较，给出 $M_4(\mathbb R)$ 中的一个可逆共轭矩阵。

</div>


## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

$M_3(M_2(k))\simeq M_6(k)\simeq M_2(M_3(k))$，所以两者等价。原代数的维数分别为四和九，故不可能同构。等价比较的是放大后的除代表，不比较矩阵外壳的大小。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

$\dim D=3^2=9$，所以 $\dim A=2^2\cdot9=36$、$\dim B=4^2\cdot9=144$，次数分别为六和十二。两者的指数都是三，且都由 $D$ 代表同一个类；具体地 $M_2(A)\simeq B$。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

若 $A_K\simeq M_r(K)$ 与 $B_K\simeq M_s(K)$，则 $(A\otimes B)_K\simeq M_{rs}(K)$，而 $(A^{\mathrm{op}})_K\simeq M_r(K)^{\mathrm{op}}\simeq M_r(K)$，最后一个同构用转置。反向不成立：取 $A=\mathbb H$、$B=\mathbb H^{\mathrm{op}}$、$K=k=\mathbb R$，其张量积已分裂，但 $A$ 仍是非分裂的除代数。只是两个类在扩张后可以互为逆元，不必各为单位。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

共轭满足 $\overline{ab}=\bar b\bar a$，故 $a\mapsto\bar a^{\mathrm{op}}$ 是到反代数的实代数同构。这给 $\mathbb H\otimes\mathbb H\simeq\mathbb H\otimes\mathbb H^{\mathrm{op}}\simeq\operatorname{End}_{\mathbb R}(\mathbb H)\simeq M_4(\mathbb R)$。其除代表是 $\mathbb R$，指数为一。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

在代数闭域上的每个中心单代数都是全矩阵代数，故等价类只有单位。标量扩张送出的是一个群同态，不要求单射；例如 $\mathbb H$ 在 $\mathbb R$ 上给非单位类，扩张到 $\mathbb C$ 后变为全矩阵代数，像为单位。因此不能从目标群平凡推出原群平凡。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

六不整除四，所以次数四的扩张不可能分裂指数六的 $D$。后一个代数的指数同时整除四和九，故整除一，只能为一，原代数已经分裂。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

$M_2(\mathbb H)$ 的次数是 $2\cdot2=4$，指数是二。对角嵌入的 $\mathbb C$ 次数为二，确实小于四，不能直接把满次数子域命题用于 $A$。但在除代表 $\mathbb H$ 中该子域恰有满次数二，所以 $\mathbb H_\mathbb C\simeq M_2(\mathbb C)$；再取二阶矩阵得到 $A_\mathbb C\simeq M_4(\mathbb C)$。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

若 $zi=-iz$，因为 $j^{-1}$ 也与 $i$ 反交换，$(zj^{-1})i=i(zj^{-1})$，所以 $zj^{-1}\in C_D(i)=\mathbb C$。故所有这样的 $z$ 恰在 $\mathbb Cj$ 中。$j^2$ 与 $i$ 交换，属于这个复数子域；又 $j$ 共轭作用在复数子域上将 $i$ 换为 $-i$，并且固定 $j^2$，所以 $j^2$ 必是实数。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

次数为六。实中心除代表只有 $\mathbb R$ 和 $\mathbb H$；若指数一得到 $M_6(\mathbb R)$，若指数二得到 $M_3(\mathbb H)$。两者复化后分别给 $M_6(\mathbb C)$ 和 $M_3(M_2(\mathbb C))\simeq M_6(\mathbb C)$。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

取 $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$，则 $J^2=-I$，$a+b\mathrm i\mapsto aI+bJ$ 给含幺实域嵌入。其次数二等于 $M_2(\mathbb R)$ 的次数，故复扩张分裂为 $M_2(\mathbb C)$。$\mathbb H$ 中也有 $\mathbb R[i]\simeq\mathbb C$，且也在复扩张后分裂；区别在于 $\mathbb H$ 原来是除代数而 $M_2(\mathbb R)$ 不是，拥有这样的子域并不决定原来的 Brauer 类。

</div>

## 第五十一章题解

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

$n=3$，故 $u^4=au$、$\sigma^3=\operatorname{id}$。先归左括号，
$$
 [(l u^2)(m u^2)](z u)
 =(l\sigma^2(m)a u)(z u)
 =l\sigma^2(m)\sigma(z)a u^2.
$$
先归右括号，$(m u^2)(z u)=m\sigma^2(z)a$，于是
$$
 (l u^2)[(m u^2)(z u)]
 =l\sigma^2(m)\sigma^4(z)a u^2
 =l\sigma^2(m)\sigma(z)a u^2 .
$$
结果完全一致，且总指数五只产生一个 $a$ 进位，剩余 $u^2$。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

由 $ul=\sigma(l)u$ 右乘 $u^{-1}$ 得 $ulu^{-1}=\sigma(l)$，迭代即 $u^i l u^{-i}=\sigma^i(l)$。若 $1\le i<n$ 且 $u^i\in L$，由 $L$ 的交换性可知它对所有 $l$ 的共轭都是恒等，即 $\sigma^i=\operatorname{id}$，与 $\sigma$ 阶为 $n$ 矛盾。更一般地，若 $x=\sum_j l_j u^j$ 与整个 $L$ 交换，则各 $l_j(\sigma^j(m)-m)$ 对所有 $m\in L$ 都为零。对每个 $j>0$ 选 $m$ 使差非零，便得 $l_j=0$，所以 $C_{A(a)}(L)=L$。其中心还要求 $l_0$ 被 $\sigma$ 固定，因此为 $k$。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

取 $b=1+\sqrt2$，则 $N(b)=(1+\sqrt2)(1-\sqrt2)=-1$。以 $1,\sqrt2$ 为有序基，左乘 $\sqrt2$ 与半线性算子 $b\sigma$ 的矩阵分别为
$$
 I=\begin{pmatrix}0&2\\1&0\end{pmatrix},
 \qquad
 J=\begin{pmatrix}1&-2\\1&-1\end{pmatrix}.
$$
这里第一列来自算子作用在 $1$ 上，第二列来自作用在 $\sqrt2$ 上。直接计算 $I^2=2I_2,J^2=-I_2$，并且
$$
 JI=\begin{pmatrix}-2&2\\-1&2\end{pmatrix},
 \qquad
 IJ=\begin{pmatrix}2&-2\\1&-2\end{pmatrix},
$$
所以 $JI=-IJ$。这些正是四元数 $(2,-1)_{\mathbb Q}$ 的定义关系。由范数判据该代数分裂，矩阵表示即为到 $M_2(\mathbb Q)$ 的同构。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

若 $(2,5)_{\mathbb Q}$ 分裂，由范数判据存在有理数 $x,y$ 满足 $x^2-2y^2=5$。清除分母后可写互素的整数三元组
$$
 X^2-2Y^2=5Z^2,\qquad Z\ne0.
$$
若 $Z$ 为奇数，右边模八为五；左边由 $\{0,1,4\}$ 减去 $\{0,2\}$，只可能为 $0,1,2,4,6,7$，不可能为五。因此 $Z$ 偶。模四右边为零，于是 $X^2-2Y^2\equiv0\pmod4$。若 $X$ 奇，则左边模四只能为一或三，故 $X$ 偶；继而 $2Y^2$ 模四为零，故 $Y$ 偶。三者皆偶与互素矛盾，范数方程无解。故 $(2,5)_{\mathbb Q}$ 不分裂，并由次数二可知它是除代数。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

任一 $a\in k^\times$ 在 $L$ 中被所有 $\sigma^i$ 固定，所以
$$
 N_{L/k}(a)=\prod_{i=0}^{3}\sigma^i(a)=a^4.
$$
因此参数 $a^4$ 一定是范数，范数判据给 $A(a^4)\simeq M_4(k)$。但范数像是一个乘法子群，从 $a^4$ 属于这个子群不能推出 $a$ 亦属于它；模范数的商群可能有非平凡四阶或二阶元素。故不能由 $A(a^4)$ 的分裂推出一般 $A(a)$ 分裂，必须另行检查 $a$ 自身是否为范数。

</div>

## 第五十二章题解

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

置 $P=(\sqrt d\otimes\sqrt d)/d$，则 $P^2=1\otimes1$，由两个 Galois 坐标映射得到 $\pi_0(P)=1,\pi_1(P)=-1$。因此
$$
 e_0=\tfrac12(1\otimes1+P),\qquad
 e_1=\tfrac12(1\otimes1-P).
$$
两元平方等于自身，乘积为零且和为一，分别只有一个坐标非零。因 $u$ 共轭把 $\sqrt d$ 送到 $-\sqrt d$，故 $w=u\otimes1$ 共轭把 $P$ 送到 $-P$，所以 $we_0w^{-1}=e_1,\ we_1w^{-1}=e_0$。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

由矩阵单位规则 $E_{ij}E_{kl}=\delta_{jk}E_{il}$，
$$
 E_{12}E_{20}=E_{10},\qquad
 E_{12}E_{10}=0,\qquad
 E_{02}E_{20}=E_{00}=e.
$$
循环代数各有 $3^2=9$ 维，所以 $C=A(a)\otimes A(b)$ 的维数是 $81$。由 $C\simeq M_3(eCe)$ 的矩阵单位同构，维数为 $9\,\dim_k(eCe)$。因此角代数的维数为九。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

参数范数商群单射到 Brauer 群，所以 $a$ 的类阶为三意味着 $[A(a)]$ 的阶也恰为三。由此 $a^3$ 属于范数像，故次数六的循环代数 $A(a^3)$ 分裂并同构于 $M_6(k)$。而模范数的 $a^2$ 类仍具有三阶（若平方类为单位，则原类的阶同时整除三和二而为一，矛盾），故不属于范数像。于是 $A(a^2)$ 不分裂。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

两个参数 $-3$ 和 $3$ 的比为 $-1=N(1+\sqrt2)$，所以它们在范数商群中的类相同，并且通过将 $j$ 换成 $(1+\sqrt2)j$ 就能把平方参数 $3$ 改为 $-3$，保持与 $\sqrt2$ 的反交换关系。因此 $(2,3)_{\mathbb Q}\simeq(2,-3)_{\mathbb Q}$（上一章已证明它们为除代数）。另一方面，矩阵角乘法公式给
$$
 (2,3)_{\mathbb Q}\otimes_{\mathbb Q}(2,3)_{\mathbb Q}
 \simeq M_2((2,9)_{\mathbb Q}).
$$
由于 $9=N(3)$，范数判据给 $(2,9)_{\mathbb Q}\simeq M_2(\mathbb Q)$，故张量积同构于 $M_4(\mathbb Q)$，维数十六。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

在 $L=\mathbb F_3[i]$ 中取 $b=1+i$。由于 $\sigma(i)=-i$、$i^2=-1$，
$$
 N(b)=(1+i)(1-i)=1-i^2=2\in\mathbb F_3^\times.
$$
因此参数 $2$ 是域范数，范数分裂判据给 $A(2)\simeq M_2(\mathbb F_3)$。也可把实施 $\sigma$ 的代数元素直接表示为 $\mathbb F_3$ 线性算子 $x\mapsto(1+i)\sigma(x)$，它平方正好为标量二，因而给所需的分裂矩阵表示。

</div>

## 第五十三章题解

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

令 $U(v)=P\sigma_0(v)$，则在矩阵上的共轭恰为 $\Phi(X)=UXU^{-1}$。迭代 $n$ 次得到 $\Phi^n(X)=U^n XU^{-n}=X$，因此 $U^n$ 与全部 $L$ 线性矩阵交换。又 $U^n$ 已是 $L$ 线性的，因为 $\sigma^n$ 为恒等。用矩阵单位 $E_{ii}$ 逐个与其交换，知其非对角条目全部为零；再用 $E_{ij}$（$i\ne j$）交换，知任意第 $i,j$ 个对角条目相等。因此 $U^n=aI_m$。$m=1$ 时结论当然成立。最后 $U$ 可逆故 $a\ne0$，并由 $U(aI_m)=\sigma(a)U$ 与 $U^n U=UU^n$ 可知 $\sigma(a)=a$，所以 $a\in k^\times$。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

$A$ 的次数为三，故 $k$ 维数九；对应的循环代数次数为四，$k$ 维数十六。二者在 $V=L^3$ 上给出交换作用，而 $\dim_k V=4\cdot3=12$。本章的定理给
$$
 A\otimes_k C(a)\simeq M_{12}(k).
$$
其 $k$ 维数为 $12^2=144$，与原张量积维数 $9\cdot16=144$ 一致。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

$U^n$ 的矩阵为 $P\sigma_0(P)\cdots\sigma_0^{n-1}(P)=a I_m$。逐个取行列式，并利用行列式多项式与域自同构相容，得到
$$
 a^m=\prod_{j=0}^{n-1}\sigma^j(\det P)=N_{L/k}(\det P).
$$
因此模范数商群中 $a^m$ 为单位。另一方面 $a^n=N_{L/k}(a)$ 也是单位陪集，故 $\bar a$ 的阶同时整除 $m,n$。由相对 Brauer 群分类，原类对应 $\overline{a^{-1}}$，它与 $\bar a$ 有相同的阶。因此该 Brauer 类的阶整除 $m,n$。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

$P$ 为实矩阵，故
$$
 U^2=P\overline P=P^2=
 \begin{pmatrix}-1&0\\0&-1\end{pmatrix}.
$$
对应周期参数为 $a=-1$，它不是 $\mathbb C/\mathbb R$ 的范数，因为任一非零复数范数为正实数。原相对 Brauer 类对应 $a^{-1}=-1$，正是实四元数 $\mathbb H$ 的非平凡类，而非分裂实矩阵代数的类。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

前一题的行列式论证说明，周期参数 $a$ 的范数陪集阶整除 $m$。同时 $a^n=N(a)$，所以阶也整除 $n$。若 $\gcd(m,n)=1$，此阶只能为一，故 $a$ 是范数，原 Brauer 类 $[A]=[C(a^{-1})]$ 为单位。因此原中心单代数已经分裂。用指数论证亦可：$\operatorname{ind}(A)$ 整除 $\deg A=m$，又整除有限分裂域次数 $n$，故指数一。两个论证都实际使用了次数互素这一条件。

</div>

## 第五十四章题解

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

设固定向量 $v_j$ 在 $k$ 上线性无关，反设存在非平凡 $L$ 线性关系。在所有关系中取非零系数个数最少的一条，重排指标并除以其中一个非零系数，写为
$$
 v_1+\sum_{j=2}^r l_jv_j=0.
$$
对任意 $g\in\Gamma$ 作用 $U_g$，这些向量均固定，所以得到同样形式但系数成为 $g(l_j)$ 的关系。两式相减得 $\sum_{j=2}^r(g(l_j)-l_j)v_j=0$。此关系若非零，非零项更少而矛盾。故对于所有 $g,j$ 都有 $g(l_j)=l_j$，即各 $l_j\in k$。于是原关系成为非平凡 $k$ 线性关系，与假设矛盾。由此直接得到固定向量的 $k$ 线性无关性蕴含其 $L$ 线性无关性。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

Galois 群为恒等与平方自同构。在特征二中 $T(1)=1+1^2=0$，确实不能用除以群阶的平均。另一方面 $\alpha^2+\alpha+1=0$ 给 $\alpha+\alpha^2=1$，所以 $T(\alpha)=1$。$1$ 被全部域自同构固定，并且是 $V=L$ 的一组单元素 $L$ 基。因此固定向量仍张成 $V$，即使从固定向量自身做未经缩放的求和可能得到零。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

$P\overline P=\operatorname{diag}(i,-1)\operatorname{diag}(-i,-1)=I_2$。给 $Q=\operatorname{diag}(1+i,i)$，两个对角项均非零。计算
$$
 \frac{1+i}{1-i}=i,\qquad \frac{i}{-i}=-1,
$$
故 $Q\overline Q^{-1}=\operatorname{diag}(i,-1)=P$。等价地，这两列向量恰是半线性算子 $P\sigma_0$ 的固定基。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

取 $U'=b^{-1}U$。由半线性有
$$
 (U')^2=b^{-1}\sigma(b)^{-1}U^2
       =(b\sigma(b))^{-1}aI=I.
$$
因此将 Galois 生成元 $\sigma$ 赋予算子 $U'$ 给出真正的半线性 Galois 群作用，单位元赋予恒等。由有限 Galois 向量空间下降定理，固定向量空间 $V^\Gamma=\ker(U'-I)$ 的任意 $k$ 基也构成 $V$ 的 $L$ 基，故 $\dim_k V^\Gamma=\dim_L V$。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

两个方程分别等价于 $P_g g(Q)=Q$、$P_g g(Q')=Q'$。令 $D=Q^{-1}Q'$，则
$$
 g(D)=g(Q)^{-1}g(Q')=(P_g^{-1}Q)^{-1}(P_g^{-1}Q')=Q^{-1}Q'=D.
$$
因为对所有 $g$ 都成立，$D$ 的条目在 Galois 不动域 $k$ 中；其行列式非零，所以 $D\in\operatorname{GL}_m(k)$。反向若 $D\in\operatorname{GL}_m(k)$，则 $g(D)=D$，因此
$$
 (QD)g(QD)^{-1}=QD\,D^{-1}g(Q)^{-1}=Qg(Q)^{-1}=P_g .
$$
所以所有解组成对右乘 $\operatorname{GL}_m(k)$ 封闭且传递的集合。

</div>

## 第五十五章题解

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

由定义
$$
 (u_g u_h)u_t=\alpha(g,h)\alpha(gh,t)u_{ght}.
$$
另一方面，
$$
 u_g(u_hu_t)=u_g\alpha(h,t)u_{ht}
 =g(\alpha(h,t))u_g u_{ht}
 =g(\alpha(h,t))\alpha(g,ht)u_{ght}.
$$
第二步用的就是实施关系 $u_g l=g(l)u_g$。由基元线性无关，结合律当且仅当两侧系数相等。若 $\alpha(h,t)$ 不在 $g$ 的不动域中，那么 $g(\alpha(h,t))$ 与 $\alpha(h,t)$ 不相等，故一般不能省略这一作用。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

归一化迫使所有包含单位指标的取值为一，只剩 $\alpha(\sigma,\sigma)=a\in L^\times$。三元组 $(\sigma,\sigma,\sigma)$ 的上循环方程为
$$
 a\cdot\alpha(1,\sigma)=\sigma(a)\cdot\alpha(\sigma,1),
$$
即 $\sigma(a)=a$，所以 $a\in k^\times$。反过来任意这样的 $a$ 均满足所有上循环方程：三个非单位指标的情形刚验证，含单位的情形由归一性直接成立。若为上边界 $\alpha=\delta b$，则 $b_1=1$，故 $a=b_\sigma\sigma(b_\sigma)=N_{L/k}(b_\sigma)$。反向若 $a=N(c)$，取 $b_1=1,b_\sigma=c$，其上边界恰给指定的 $\alpha$。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

系数 $\pm1$ 在底域中，故所有 Galois 自同构均固定它们。两侧上循环方程的指数分别为
$p_1q_2+(p_1+q_1)r_2$ 与 $q_1r_2+p_1(q_2+r_2)$，在 $\mathbb F_2$ 中完全相同，且任一因子为零向量时系数为一，所以是归一化二阶上循环。对 $p=(1,0),q=(0,1)$，
$$
 u_pu_q=-u_{(1,1)},\qquad u_qu_p=u_{(1,1)}.
$$
特征不为二保证两者不同。但这只能说明代数不交换，不能推出不分裂，因为分裂的全矩阵代数通常也不交换。是否分裂还需判断该上循环是否为带 Galois 作用的上边界。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

由上循环方程在 $(g,g^{-1},g)$ 的特例给 $\alpha(g,g^{-1})=g(\alpha(g^{-1},g))$。所以
$$
 \begin{aligned}
 (\alpha(g^{-1},g)^{-1}u_{g^{-1}})u_g&=1,\\
 u_g(\alpha(g^{-1},g)^{-1}u_{g^{-1}})
 &=g(\alpha(g^{-1},g))^{-1}\alpha(g,g^{-1})=1.
 \end{aligned}
$$
这就是 $u_g$ 的双侧逆元。然后由 $u_g l=g(l)u_g$ 右乘该逆，得 $u_g l u_g^{-1}=g(l)$。若 $g\ne1$，存在 $l$ 使 $g(l)\ne l$，所以 $u_g$ 不会与全部 $L$ 元素交换，不在其中心化子中。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

记 $u=u_\sigma$。由 $u^2=\alpha(\sigma,\sigma)u_{\sigma^2}$，继而
$$
 u^3=\alpha(\sigma,\sigma)\alpha(\sigma^2,\sigma)u_1
     =a.
$$
两因子非零，所以 $a\in L^\times$。因为 $u^3$ 是 $u$ 的幂，$u$ 与 $u^3=a$ 交换；而实施关系给 $ua=\sigma(a)u$，故 $(a-\sigma(a))u=0$。$u$ 可逆，推出 $a=\sigma(a)$，即 $a\in k^\times$。

</div>

## 第五十六章题解

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

对简单张量 $d=x\otimes y$，直接求
$$
 \begin{aligned}
 \pi_t((g\otimes g)d)
 &=g(x)\,t(g(y))
 =g(x\, (g^{-1}tg)(y))\\
 &=g(\pi_{g^{-1}tg}(d)).
 \end{aligned}
$$
两边对 $d$ 都可加，且经底域标量乘法相容，故等式在全部 $D=L\otimes_k L$ 成立。若 $d=e_1$，右边为一当且仅当 $g^{-1}tg=1$，即 $t=1$；其他坐标为零。因此 $(g\otimes g)e_1=e_1$，即使 $G$ 非交换也如此。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

由实施关系可知 $w_h^{-1}w_k$ 的共轭在 $D$ 上实施 $(h^{-1}k)\otimes\operatorname{id}$，故
$$
 (w_h^{-1}w_k)e(w_h^{-1}w_k)^{-1}=e_{h^{-1}k}.
$$
若 $h\ne k$，$e$ 与 $e_{h^{-1}k}$ 正交，所以 $e w_h^{-1}w_k e=0$。若 $h=k$，中间乘积就是单位，从而 $e w_h^{-1}w_k e=e$。代入定义得到
$$
 E_{gh}E_{kl}=w_g e(w_h^{-1}w_k)e w_l^{-1}
             =\delta_{h,k}w_g e w_l^{-1}=\delta_{h,k}E_{gl}.
$$
这个计算只用 $w_h^{-1}w_k$ 的共轭作用与可逆性；即便 $w_gw_h$ 和 $w_{gh}$ 相差非零 $L$ 系数，结论仍成立，因为该系数不影响它们在 $D$ 上的共轭自同构。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

若 $[C(\alpha)]=[C(\beta)]$，由乘法公式与逆上循环给 $[C(\alpha\beta^{-1})]=[k]$。于是 $C(\alpha\beta^{-1})$ 分裂，按上边界分裂判据，存在 $b:G\to L^\times$ 使 $\alpha\beta^{-1}=\delta b$。所以 $\alpha=\beta\,\delta b$。在 $C(\beta)$ 中将实施元 $u_g$ 改成 $b_g u_g$，恰实现乘法系数 $\alpha$，从而给从 $C(\alpha)$ 到 $C(\beta)$ 的保单位同构，且固定内部子域 $L$。各个新实施基只是原基乘非零标量，故映射确为线性双射。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

令 $b_g=\det P_g\in L^\times$，则 $b_1=1$。由于行列式与域自同构相容，对给定矩阵等式取行列式得到
$$
 b_g\,g(b_h)=\alpha(g,h)^m\,b_{gh}.
$$
所以 $\alpha(g,h)^m=b_g g(b_h)/b_{gh}=(\delta b)(g,h)$，即 $\alpha^m$ 是上边界，故对应的上同调类的阶整除 $m$。原 Brauer 类是 $[C(\alpha^{-1})]$，与 $[C(\alpha)]$ 的阶相同；由二阶上同调分类，其阶也整除 $m$。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

记 $n=|G|$。对上循环方程
$\alpha(g,h)\alpha(gh,t)=g(\alpha(h,t))\alpha(g,ht)$
中的 $t$ 遍历全群求乘积，左边成为 $\alpha(g,h)^n b_{gh}$。右边的首因子乘积为 $g(b_h)$，而 $t\mapsto ht$ 是 $G$ 的双射，所以后因子乘积为 $b_g$。故
$$
 \alpha(g,h)^n b_{gh}=g(b_h)b_g,\qquad
 \alpha^n=\delta b .
$$
归一性保证 $b_1=1$，这确为归一化上边界。因此整个相对 Brauer 群的每个元素的阶都整除 $n$。结合前一题，给定被 $L$ 分裂的次数 $m$ 的中心单代数，其类的阶同时整除 $m$ 与 $n$；若二者互素，则类为单位，所以原代数在底域上已经分裂。

</div>

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**解。** $D$ 的次数三，所以 $\dim_F D=9$。$A=M_4(D)$ 的次数为 $4\cdot3=12$，指数为三，总维数 $12^2=144$。其右理想由 $D^4$ 的右 $D$ 子空间参数化，该子空间的秩 $k$ 可为 $0,1,2,3,4$。约化维数为 $kd=3k$，故可能取
$$
 0,3,6,9,12.
$$
对应的 $F$ 维数为次数十二乘约化维数，即 $0,36,72,108,144$。不存在约化维数一的右理想，故原代数不分裂。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**解。** 算子属于 $J_U\cap J_{U'}$，恰当且仅当其全部列同时属于 $U$ 与 $U'$，也即其像含于 $U\cap U'$，这给第一个等式。对于和，若 $T=S+S'$ 且 $S\in J_U,S'\in J_{U'}$，则列向量之和属于 $U+U'$，故 $J_U+J_{U'}\subseteq J_{U+U'}$。反过来，若 $T\in J_{U+U'}$，其每一列 $t_j$ 可独立拆为 $u_j+u'_j$，其中 $u_j\in U,u'_j\in U'$。以两组列组成矩阵 $S,S'$，分别属于 $J_U,J_{U'}$，且 $T=S+S'$。这给反向包含。这里考察的是所有像含于指定空间的算子：对两个固定矩阵 $S,S'$，$\operatorname{im}(S+S')$ 一般只包含于 $\operatorname{im}S+\operatorname{im}S'$，不必等于，矩阵 $S'$ 取为 $-S\ne0$ 就是反例。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**解。** $n=6,d=3$，按点存在判据，$\mathrm{SB}_h(A)(F)$ 非空恰当且仅当 $3\mid h$，在题给范围内只有 $h=3$。在代数闭包上各簇同构于 Grassmann 簇 $\operatorname{Gr}_h(\overline F^6)$，故维数 $h(6-h)$，依次为 $5,8,9,8,5$。没有 $F$ 值点并不表示簇为空或维数为零，它在分裂域上有整个相应维数的 Grassmann 簇。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**解。** 右理想由两列均在 $U$ 中的矩阵组成，即
$$
 J_U=\left\{\begin{pmatrix}a&b\\ta&tb\end{pmatrix}:a,b\in F\right\}.
$$
对任意 $C=\begin{pmatrix}p&q\\r&s\end{pmatrix}$，右乘得到
$$
 \begin{pmatrix}ap+br&aq+bs\\t(ap+br)&t(aq+bs)\end{pmatrix},
$$
仍在上述集合，因此确为右理想。其 $F$ 维数为二，代数次数二，故约化维数为一。这对应射影直线中有限参数 $t$ 的坐标片；另一条未覆盖直线 $F(0,1)^\mathsf T$ 对应第一行恒零的右理想。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**解。** 在实数域上方程 $a^2+b^2+c^2=0$ 仅有零解，或直接由 $\mathbb H$ 是次数二的中心除代数得到其指数二，因此不存在约化维数一右理想。扩张到 $\mathbb C$ 后，记复数虚单位为 $\iota$，取矩阵表示
$$
 i\mapsto\begin{pmatrix}\iota&0\\0&-\iota\end{pmatrix},
 \qquad j\mapsto\begin{pmatrix}0&1\\-1&0\end{pmatrix},
 \qquad k\mapsto ij.
$$
它们满足 $i^2=j^2=-1,ij=-ji$，并且 $1,i,j,k$ 的像线性无关，从维数四知此为 $\mathbb H_\mathbb C\cong M_2(\mathbb C)$ 的同构。纯虚元素 $i+\iota j$ 对应非零矩阵 $\begin{pmatrix}\iota&\iota\\-\iota&-\iota\end{pmatrix}$，它平方为零，其像为直线 $U=\mathbb C(1,-1)^\mathsf T$。由 57.1，所有列在该直线中的矩阵构成约化维数一右理想；这给出一个具体的复值点。实际上所有 $\mathbb C^2$ 中的直线都产生这样的右理想，故复扩张后的簇为 $\mathbb P^1_\mathbb C$。

</div>

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**解。** 由 (58.2)，在广义 Severi–Brauer 簇的函数域上，新的指数整除原指数六与所选约化维数 $h$ 的最大公因数。故当 $h=5$，最大公因数为一，必须分裂。当 $h=6$，最大公因数为六，新指数可能受到的整除约束为 $d'\in\{1,2,3,6\}$；本章没有证明它必取其中任何一个具体值。当 $h=8$，最大公因数为二，新指数只能为一或二，但不能仅凭该约束断言必定分裂。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**解。** $A=M_2(D)$ 的次数六、指数三。无限域上，58.3 的满次数分离子域定理给 $D$ 中一个次数三的分离域扩张 $E/F$，满次数子域分裂 $D$，从而分裂 $A$。所以 $\mathrm{SB}(A)(E)$ 非空。取该点的像，其剩余域 $\kappa$ 嵌入 $E$，且 $A_\kappa$ 分裂。由分裂域次数整除定理 $3\mid[\kappa:F]$，而 $[\kappa:F]\mid3$，故该剩余域为 $E$，给出次数三的分离闭点。对任一闭点同样有 $3\mid[\kappa(x):F]$，因而不可能存在次数一、二或四的闭点。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**解。** $X$ 是几何整簇，故其泛点的剩余域就是 $F(X)$；自然的泛点态射 $\operatorname{Spec}F(X)\to X$ 是一个 $F(X)$ 值点。根据 57.6，存在该点意味着 $A_{F(X)}$ 存在约化维数一右理想，故其指数为一即分裂。这个论证没有构造底域值点，不能反向推断 $A$ 在 $F$ 上分裂。例如 $F=\mathbb R,A=\mathbb H$ 时，$A$ 的指数为二，故 $X(\mathbb R)$ 为空，但 $X$ 仍是整簇，其函数域泛点给出约化维数一右理想，$\mathbb H\otimes_\mathbb R\mathbb R(X)$ 分裂。这只是扩域后的现象，不意味着原代数已经分裂。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**解。** $D$ 次数四，$A=M_3(D)$ 次数十二，二者 Brauer 类相同。因此定理给出
$$
 \mathrm{SB}(D)\times\mathbb P_F^{11}
 \quad\dashrightarrow\quad
 \mathrm{SB}(A)\times\mathbb P_F^3
$$
的双有理等价。左侧维数为 $(4-1)+11=14$，右侧为 $(12-1)+3=14$。这个结论不是说两个原簇双有理：原簇的维数分别为三与十一，无法在不添加超越变量的情况下双有理。两边添加的射影空间恰补据各自所缺的维数。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**解。** 若存在有理映射 $\mathbb P_F^q\dashrightarrow\mathrm{SB}(A)$，则它在某个非空开集 $U\subseteq\mathbb P_F^q$ 上是态射。由于 $F$ 无限，取与 $U$ 相交的标准仿射片，其中存在非空主开集 $D(f)$ 包含于 $U$；非零多项式 $f$ 在 $F^q$ 上不可能处处为零，故有 $F$ 值点位于 $U$。将该点代入态射得到 $\mathrm{SB}(A)$ 的 $F$ 值点，由判据知 $A$ 分裂。若 $q=0$，射影空间本身就是一点，论证直接成立。反之，若 $A$ 分裂，则 Severi–Brauer 簇为射影空间并存在 $F$ 值点；取映到该点的常值态射，就得到题中的有理映射。这里不要求映射占优，故反向对每个 $q\ge0$ 都成立。

</div>

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**解。** 代数自身已为全矩阵代数，无需扩域。因为给定矩阵上三角，约化特征多项式为
$$
 \chi_a^\mathrm{red}(t)=(t-1)(t-3)(t+1)
                         =t^3-3t^2-t+3.
$$
故约化迹为 $1+3-1=3$，约化范数为 $1\cdot3\cdot(-1)=-3$（这些整数都取其在 $F$ 中的像）。左乘算子作用在九维矩阵空间上，其特征多项式由 (59.5) 得
$$
 (t-1)^3(t-3)^3(t+1)^3.
$$
此式即使因特征使某些根重合仍成立。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**解。** $a=\begin{pmatrix}1&0\\0&0\end{pmatrix}$，所以 $\operatorname{Trd}(a)=1$、$\operatorname{Nrd}(a)=0$。左乘 $E_{11}$ 保留矩阵第一行而使第二行变为零，作用在四维向量空间上，有两个特征值一及两个特征值零，普通迹为 $2=0$ 在 $\mathbb F_2$ 中成立。故普通迹为零，却有非零约化迹；且代数次数二在底域中等于零，不存在可用来恢复的除法。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**解。** 四元数的标量部为一，三个纯虚分量为 $2,-1,3$，故约化迹为二、约化范数为 $1+4+1+9=15$。因此
$$
 \chi_a^\mathrm{red}(t)=t^2-2t+15,
 \qquad \det(L_a)=15^2=225.
$$
由四元数共轭或约化 Cayley–Hamilton，
$$
 a^{-1}=\frac{1-2i+j-3k}{15}.
$$
确实 $a(1-2i+j-3k)=15=(1-2i+j-3k)a$，故是双侧逆元。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**解。** 选一个分裂同构，使 $a$ 对应矩阵 $T$。标量元素 $\lambda1$ 对应 $\lambda I_n$，所以
$$
 \chi_{a+\lambda1}^\mathrm{red}(t)
 =\det(tI_n-T-\lambda I_n)
 =\det((t-\lambda)I_n-T)
 =\chi_a^\mathrm{red}(t-\lambda).
$$
约化迹直接由矩阵迹线性性得到 $\operatorname{Trd}(a+\lambda1)=\operatorname{Trd}(a)+n\lambda$。等式都在 $F$ 内成立并适用于任意特征。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**解。** 次数二时约化 Cayley–Hamilton 写作
$$
 a^2-\operatorname{Trd}(a)a+\operatorname{Nrd}(a)1=0.
$$
移项给
$$
 a(\operatorname{Trd}(a)1-a)=\operatorname{Nrd}(a)1
 = (\operatorname{Trd}(a)1-a)a.
$$
当范数非零时将两边乘中心标量 $\operatorname{Nrd}(a)^{-1}$ 即得双侧逆元公式。这个推导只除以非零范数，没有除以次数二；当特征二时负号与正号相同，但上式的恒等式和逆元仍然成立。

</div>

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**解。** 这里 $e=3,n=12$，分裂后的三个特征空间各有维数 $k=12/3=4$。中心化子 $C=C_A(E)$ 在 $E$ 上次数为四，所以
$$
 \dim_E C=4^2=16,\qquad\dim_F C=3\cdot16=48.
$$
对 $x\in E$，约化特征多项式是 $(N_{E/F}(t-x))^4$，比较迹范数得到
$$
 \operatorname{Trd}_A(x)=4\operatorname{Tr}_{E/F}(x),\qquad
 \operatorname{Nrd}_A(x)=N_{E/F}(x)^4.
$$
其中迹公式中的四是底域里的整数标量，因此即使底域特征二、该标量为零，公式仍成立。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**解。** $n=2,e=2$，所以中心化子在 $E$ 上次数为一，必为 $E$ 自身。也能直接看出实四元数中与 $i$ 交换的恰为 $a+bi$ 形式的元素；$j,k$ 分量反交换。公式 (60.4) 中 $n/e=1$，于是
$$
 \operatorname{Trd}_{\mathbb H}(a+bi)=\operatorname{Tr}_{\mathbb C/\mathbb R}(a+b\iota)=2a,
 \quad
 \operatorname{Nrd}_{\mathbb H}(a+bi)=N_{\mathbb C/\mathbb R}(a+b\iota)=a^2+b^2.
$$
这与第五十九章完整四元数范数的纯 $i$ 分量特殊化一致。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**解。** 对矩阵单位，
$$
 \operatorname{Trd}(E_{ij}E_{kl})
   =\delta_{jk}\operatorname{tr}(E_{il})
   =\delta_{jk}\delta_{il}.
$$
因此每个基元 $E_{ij}$ 恰与 $E_{ji}$ 配对为一，Gram 矩阵为置换矩阵，任意域特征皆可逆。普通左乘迹配对等于 $2\operatorname{Trd}(ab)$，在特征二下恒为零。限制到标量子域 $F1$ 上，$B_A(\lambda1,\mu1)=2\lambda\mu=0$，而该子空间维数一，故限制型退化。这并不影响整个矩阵空间上配对的非退化。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**解。** 直接展开
$$
 \det(a+sb)=(u+sx)(v+sw)-s^2yz
 =uv+s(vx+uw)+s^2(xw-yz).
$$
一次项系数为 $vx+uw$。另一方面 $\operatorname{Nrd}(a)=uv$，
$$
 a^{-1}b=\begin{pmatrix}x/u&y/u\\z/v&w/v\end{pmatrix},
 \qquad
 \operatorname{Trd}(a^{-1}b)=x/u+w/v.
$$
故 (60.6) 给 $uv(x/u+w/v)=vx+uw$，与直接展开一致；$u,v$ 非零保证这两个除法合法。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**解。** $\operatorname{Nrd}(1+i)=2$。形式展开
$$
 \operatorname{Nrd}(a+sb)=(1+st)^2+(1+sx)^2+s^2y^2+s^2z^2
 =2+2s(t+x)+s^2(t^2+x^2+y^2+z^2).
$$
因此 $d\operatorname{Nrd}_a(b)=2(t+x)$。也可用 $a^{-1}=(1-i)/2$，乘出 $a^{-1}b$ 的实部为 $(t+x)/2$，所以其约化迹为 $t+x$，再乘原范数二得到同样结果。范数固定为二要求一阶项为零，故切方向为满足 $t+x=0$ 的全部实四元数 $b$，形成三维实线性空间。这里仅要求一阶变化为零，不能断言沿该切向量的整条直线范数恒为二。

</div>

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**解。** 取矩阵单位 $a=E_{12},b=E_{21}$，则
$$
 [a,b]=E_{11}-E_{22}=E_{11}+E_{22}=I_2
$$
因为特征为二。全矩阵代数的约化迹就是普通矩阵迹，所以 $\operatorname{Trd}(I_2)=\operatorname{tr}(I_2)=2=0$ 在 $\mathbb F_2$ 中成立。这正符合 (61.1)：单位虽然非零，但在特征除以代数次数的情况下也位于约化迹的核中。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**解。** 对 $x=\begin{pmatrix}a&b\\d&e\end{pmatrix}$，直接计算
$$
 [c,x]=\begin{pmatrix}0&(\lambda-\mu)b\\(\mu-\lambda)d&0\end{pmatrix}.
$$
所以方程可解恰当且仅当 $z_{11}=z_{22}=0$，此时全部解为
$$
 x=\begin{pmatrix}
 a&z_{12}/(\lambda-\mu)\\
 z_{21}/(\mu-\lambda)&e
 \end{pmatrix},\qquad a,e\in F\text{ 任意}.
$$
中心化子正好是对角矩阵子空间，对其按矩阵迹配对的正交补正好是零对角线矩阵，与 (61.2) 一致。一个迹为零但对角线非零的矩阵（例如 $\operatorname{diag}(1,-1)$）不在这个固定交换子的像内。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**解。** 四个元素为 $0,1,\alpha,1+\alpha$。Frobenius 作用满足 $\sigma(0)=0,\sigma(1)=1,\sigma(\alpha)=1+\alpha,\sigma(1+\alpha)=\alpha$。域迹为 $x+\sigma(x)$，依次给出 $0,0,1,1$。因特征二，$\sigma(x)-x=\sigma(x)+x$，其取值也是 $0,0,1,1$，像恰为 $\{0,1\}$。域迹的核正是 $\{0,1\}$，两者相等。特别地 $\sigma(\alpha)-\alpha=1$，虽然扩张次数二在底域中为零，加法 Hilbert 90 仍成立。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**解。** 取 $E=\mathbb R[i]$，$u=j,c=i$。目标元素为 $3i+(2-i)j$，所以令
$$
 v=\frac{2-i}{2i}j=(-\tfrac12-i)j=-\tfrac12 j-k,
 \qquad y_0=-\tfrac32 i.
$$
四元数乘法给 $[i,j]=2k$、$[i,k]=-2j$、$[j,k]=2i$，故
$$
 [i,v]=-k+2j.
$$
又 $j^{-1}=-j$，$y_0j^{-1}=\tfrac32 k$，故 $[j,y_0j^{-1}]=3i$。两项相加为 $3i+2j-k$，完成核对。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**解。** 这里 $n=8,e=4$，由第六十章，$C_A(c)=C_A(F[c])$ 是次数 $8/4=2$ 的中心单 $F[c]$ 代数，其 $F$ 维数为 $4\cdot2^2=16$。固定交换子像的维数为
$$
 \dim_F[c,A]=\dim_FA-\dim_FC_A(c)=64-16=48.
$$
但零约化迹空间维数为 $64-1=63$，显著大于 $48$。因此存在零约化迹元素不属于固定 $c$ 的交换子像；准确判据是同时对中心化子的全部元素作约化迹正交，而不是只对单位元正交。

</div>

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**解。** $D=\mathbb H$ 的次数二，在复分裂表示下，基本行加法矩阵为块三角矩阵、单位对角块，因此约化范数等于一。两行交换在四维复矩阵表示上交换两对坐标，范数为 $(-1)^2=1$。最后，块对角矩阵 $\operatorname{diag}(2,j)$ 的范数为
$$
 \operatorname{Nrd}_{\mathbb H}(2)\operatorname{Nrd}_{\mathbb H}(j)
 =2^2\cdot1=4.
$$
三者的范数均为正，与实四元数矩阵代数的范数像 $\mathbb R_{>0}$ 一致。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**解。** 由矩阵放大范数像定理 (62.2)，每个可逆 $T\in M_m(D)$ 的约化范数都属于 $\operatorname{Nrd}_D(D^\times)$。因此若 $z$ 不在这个像内，则任何可逆矩阵的范数都不能等于 $z$。例如对 $D=\mathbb H,F=\mathbb R$，范数像为正实数，故 $M_m(\mathbb H)^\times$ 中不存在约化范数等于负一的矩阵。即使增大矩阵阶数也无法改变这个障碍。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**解。** 由等式 $y/\sigma(y)=y'/\sigma(y')$，交叉相乘得到 $y'\sigma(y)=y\sigma(y')$。两边除以 $y\sigma(y)$，有
$$
 \frac{y'}y=\frac{\sigma(y')}{\sigma(y)}
 =\sigma\left(\frac{y'}y\right).
$$
该比值为非零且被非平凡自同构固定，故属于 $F^\times$。反过来若将一组见证 $y$ 乘以任意 $a\in F^\times$，则 $(ay)/\sigma(ay)=y/\sigma(y)$ 不变。因此所有见证构成 $yF^\times$ 这一乘法陪集。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**解。** 有 $jij^{-1}=-i$，于是 $j(1+i)^{-1}j^{-1}=(1-i)^{-1}=(1+i)/2$。故
$$
 [1+i,j]_{\mathrm{mult}}=(1+i)\frac{1+i}{2}=i.
$$
又 $i^{-1}=-i$，$ji^{-1}j^{-1}=i$，因此
$$
 [i,j]_{\mathrm{mult}}=i\cdot i=-1.
$$
范数分别为二者平方模长 $\operatorname{Nrd}(i)=1$、$\operatorname{Nrd}(-1)=1$。这与任意乘法交换子的范数为一的结论吻合。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**解。** $x$ 位于二次子域 $E=\mathbb R[k]$，域范数 $(3/5)^2+(4/5)^2=1$。因为 $ik=-ki$ 且 $i^{-1}=-i$，有 $iki^{-1}=-k$，所以取 $u=i$ 实现该子域的非平凡共轭。选择 $y=2+k$（与 $1+x$ 相差一个非零实标量），则 $\sigma(y)=2-k$，
$$
 [y,u]_{\mathrm{mult}}=\frac{2+k}{2-k}
 =\frac{(2+k)^2}{(2-k)(2+k)}
 =\frac{3+4k}{5}=x.
$$
分母 $(2-k)(2+k)=5\ne0$，故所选 $y,u$ 可逆，计算成立。显式共轭作用证明这个交换子并非仅靠群存在性宣称得出。

</div>

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**解。** $d=18=2\cdot3^2$、$q=6=2\cdot3$。由 $d'\mid18$ 且 $18\mid6d'$ 得 $v_2(d')\in\{0,1\}$、$v_3(d')\in\{1,2\}$，故允许的指数为 $3,6,9,18$。如果 $q=7$，则 $7$ 与 $18$ 互素，由 $18\mid7d'$ 得 $18\mid d'$，又 $d'\mid18$，故 $d'=18$。无需假设扩张分离。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**解。** 分裂域次数都必须被原指数整除，故原指数 $d$ 整除 $\gcd(12,18)=6$。若周期为六，由周期整除指数反得 $6\mid d$，所以 $d=6$。若周期为二，则周期与指数具有相同素因子，故指数是二的正整数幂；同时它又整除六，因此只能为二。后一步实际使用了素因子一致，比仅使用周期整除指数更强（否则还不能排除六）。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**解。** 指数 $30=2\cdot3\cdot5$ 平方自由，周期整除三十且必须含有素因子 $2,3,5$，所以周期恰为三十。若指数为 $72=2^3\cdot3^2$，则周期形如 $2^a3^b$，其中 $1\le a\le3$，$1\le b\le2$。所有允许值为
$$
 6,12,18,24,36,72.
$$
这只是由本章两项约束推出的候选集合，并非已经构造出每个候选值所对应的中心单代数。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**解。** $|G|=60=2^2\cdot3\cdot5$，故 Sylow 三子群的阶为三。由 Galois 对应，
$$
 [E:F]=60/3=20,\qquad[L:E]=3.
$$
原指数十二的三主部分为三，由 (63.6)，$\operatorname{ind}(A_E)=3$。也可直接核对：新指数整除 $[L:E]=3$（因为 $L$ 分裂 $A_E$），且扩张 $[E:F]=20$ 与三互素，故原指数中的一个三次幂必须保留，得到唯一答案三。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**解。** 记 $d_0,d_1,d_2$ 分别为原代数及在 $E,K$ 上的指数，记 $q_1=[E:F]$、$q_2=[K:E]$。两次应用 (63.1)，有
$$
 d_2\mid d_1\mid d_0,\qquad
 d_0\mid q_1d_1,\quad d_1\mid q_2d_2.
$$
对任意素数 $p$ 取 $p$ 进赋值，得到
$$
 \begin{aligned}
 0&\le v_p(d_0)-v_p(d_1)\le v_p(q_1),\\
 0&\le v_p(d_1)-v_p(d_2)\le v_p(q_2),\\
 0&\le v_p(d_0)-v_p(d_2)\le v_p(q_1)+v_p(q_2).
 \end{aligned}
$$
若 $\gcd(q_2,d_1)=1$，因为 $d_1\mid q_2d_2$，Euclid 引理迫使 $d_1\mid d_2$；再利用 $d_2\mid d_1$，得 $d_2=d_1$。

</div>

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**解。** $r=15=3\cdot5$。要求 $u_3\equiv1\pmod3$、$u_3\equiv0\pmod5$，可以取 $u_3=10$；要求 $u_5\equiv0\pmod3$、$u_5\equiv1\pmod5$，可以取 $u_5=6$。所以 $\alpha_3=10\alpha$、$\alpha_5=6\alpha$。因原类阶十五，$10\alpha$ 的阶是 $15/\gcd(15,10)=3$，$6\alpha$ 的阶是 $15/\gcd(15,6)=5$。而两者相加得 $16\alpha=\alpha$（因为 $15\alpha=0$），验证主分解。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**解。** 周期六分成二主周期二、三主周期三。指数三十六分成 $2^2\cdot3^2=4\cdot9$，根据 (64.2)，二主类的指数为四，三主类指数为九。设两主类的除代表分别为 $D_2,D_3$，原类除代表为 $D$。主分解说明 $D_2\otimes_FD_3$ 的 Brauer 类为原类且次数 $4\cdot9=36$，等于原指数，故该张量积本身为除代数，并由唯一除代表得 $D\cong D_2\otimes_FD_3$。以上均为从假定的周期、指数推论出的结构结论，尚未给出代数的存在构造。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**解。** 两个中心除代数的次数就是各自指数，即五与八；它们互素，所以由 (64.3)，张量积的指数为 $5\cdot8=40$，又张量积次数也是四十，因此矩阵块大小为一，张量积仍是除代数。两个类的周期五与二互素，和的阶为它们的乘积十（见本章主分解的唯一性，亦可直接用下一题的群论论证）。因此所给条件下张量积的周期十、指数四十。这里仍以题设两个除代数的存在为前提。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**解。** $d=60=2^2\cdot3\cdot5$，所以主分量指数依次为四、三、五。扩张次数 $q=6$ 的二、三赋值各为一，五赋值为零：（1）二主分量的指数可为二或四；（2）三主分量的指数可为一或三；（3）五主分量指数必须保持为五。依据扩域后的主分解相乘，全指数允许为
$$
 2\cdot1\cdot5=10,\quad 4\cdot1\cdot5=20,\quad
 2\cdot3\cdot5=30,\quad 4\cdot3\cdot5=60.
$$
这里得到的是整除约束的所有候选，而不是在具体域上每个候选均可实现的证明。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**解。** 设阿贝尔群元素 $x,y$ 的阶分别为 $r,s$，$\gcd(r,s)=1$。$rs(x+y)=0$，故和的阶整除 $rs$。若 $k(x+y)=0$，则 $kx=-ky$。两边乘 $s$ 得 $skx=0$，所以 $r\mid sk$，因 $r,s$ 互素得 $r\mid k$；同理两边乘 $r$ 得 $s\mid k$。由互素性 $rs\mid k$，故最小正的这样的 $k$ 为 $rs$。对于互素指数的中心单代数，其周期分别整除各自指数，因而周期互素，可以在 Brauer 群中直接采用该论证。反之若两个中心除代数互为反代数，Brauer 类相加为零，张量积由第四十九章的包络同构分裂为 $M_{d^2}(F)$，其中 $d$ 是除代数次数。若 $d>1$，该矩阵代数有非零非可逆元素（例如一个矩阵单位），所以不是除代数。这说明指数互素的重要性。

</div>

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**解。** 由赋值定义
$$
 v(t_1^{-100}t_2)=(-100,1),\qquad v(t_1^5)=(5,0).
$$
先比较第二坐标即外层 $t_2$ 次数，故 $(5,0)<(-100,1)$。两个值不同，所以和的赋值恰为较小者 $(5,0)$。虽然前一个单项式的指数总和为负九十九，远小于后者的五，但此赋值不是指数总和，而是先比较外层次数的有序向量值。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**解。** $z$ 的常数项值 $(0,0)$，项 $t_2^{-1}x$ 的值 $(1/2,-1)$，其第二坐标更小，故最低项为 $t_2^{-1}x$。$z'$ 中 $x$ 的值 $(1/2,0)$，$y$ 的值 $(0,1/2)$，故最低项为 $x$。乘积最低项是
$$
 t_2^{-1}x\cdot x=t_1t_2^{-1},
 \qquad\omega(zz')=(1,-1).
$$
其余三项为 $x,y,t_2^{-1}xy$，赋值分别为 $(1/2,0),(0,1/2),(1/2,-1/2)$。它们的第二坐标均大于负一，因此最低项唯一，且它所在的基元即常数基元，没有其他项能抵消其系数。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**解。** $r=3$ 时是三个独立变量对上的四元数因子的张量积。其向量空间维数为 $4^3=64$，次数为 $2^3=8$。第六十五章最低值论证证明它是除代数，因此指数为八；各四元数的 Brauer 类均被二消去，整体类非零，故周期为二。根据有限分裂域次数约束，任一有限分裂域次数必须是八的倍数，所以任何正次数小于八的有限扩张都不能分裂它。65.5 的显式满次数子域确实给出次数八的分离分裂域。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**解。** $x_1,x_2$ 来自不同的张量因子，彼此交换，满足 $x_1^2=t_1,x_2^2=t_3$。因此所生成交换子代数被 $1,x_1,x_2,x_1x_2$ 张成；这四个元素是张量积标准基中的不同元素，故线性无关。它的维数为四且嵌入除代数，无非零零因子，有限维交换整域必是域。因此 $E=F[x_1,x_2]$ 为次数四扩张。两个生成元各满足可分的二次多项式（特征不为二且参数非零），所以整个扩张分离。原张量除代数的次数也为四，按满次数内部子域分裂定理，$E$ 是分裂域。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**解。** 若 $a=c^2$、$c\in F^\times$，四元数关系给
$$
 (x-c)(x+c)=x^2-c^2=0.
$$
两个因子均非零，因为 $1,x$ 是标准基中的不同向量，故代数含非零零因子。赋值证明要求 $\tfrac12v(a)$ 模整数值群不为零，并与另一基元的分数值区分开；但 $v(a)=2v(c)$，于是 $\tfrac12v(a)=v(c)$ 已在整数值群中。因而 $x$ 与标量 $c$ 可具有相同值，$x-c$ 的最低项不再唯一，最高独立性假设失败。即使 $b$ 仍有独立的 Laurent 值，也无法挽救这个失效。

</div>

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

**解。** 取 $x^6=t_1$，在代数闭包中全部根为 $x\zeta^j$，其中 $\zeta$ 为原始六次单位根。若存在首一次数 $h=2$ 或 $3$ 的因子，常数项 $c$ 便是这 $h$ 个根的乘积乘一个符号，因此 $c^6=\pm t_1^h$。赋值给 $6v(c)=h e_1$，其右侧在第一坐标为二或三，不可能在 $6\mathbb Z^2$ 中，矛盾。同一论证实际上适用于 $1\le h<6$，所以 $X^6-t_1$ 不可约。其六个不同根全在 $F(x)$ 中，因为 $\zeta\in F$；故其扩张为次数六的循环 Galois 扩张，生成自同构 $x\mapsto\zeta x$。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

**解。** 在 $F=k((t_1))((t_2))$ 上，$v(a)=e_1,v(b)=e_2$。由 (66.4)，任意非零域范数的值属于 $3\Gamma+\mathbb Ze_1$，其中第二个坐标必须被三整除。然而 $v(b)=e_2$ 与 $v(b^2)=2e_2$ 的第二坐标分别为一、二，故均不是范数。另一方面，因为 $b$ 在底域，扩张次数三意味着 $N_{E/F}(b)=b^3$。所以 $b$ 在范数商群中的阶为三，按循环符号 Brauer 类分类，单符号代数的周期恰为三（其指数也为三）。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

**解。** 有三个次数四的符号因子，每个代数向量空间维数 $4^2=16$，故张量积维数 $16^3=4096$、次数 $4^3=64$。第 66.4 节赋值论证保证它仍是除代数，指数为六十四；第 66.5 节扩张消去其他因子后保留首个周期四，所以整体周期恰为四。任意有限分裂域次数被指数六十四整除，而取内部交换子域 $F[x_1,x_2,x_3]$ 得到次数 $4^3=64$ 的分离分裂域。因此最小有限分裂域次数也是六十四。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

**解。** 取原始三次单位根 $\zeta$，令
$$
 X=\begin{pmatrix}c&0&0\\0&c\zeta^{-1}&0\\0&0&c\zeta^{-2}\end{pmatrix},
 \qquad
 Y=\begin{pmatrix}0&0&b\\1&0&0\\0&1&0\end{pmatrix}.
$$
$Y$ 将基向量依次向后移动一个位置，并在从最后一个返回第一个时乘以 $b$，因此三次作用后每个基向量恰乘一次 $b$，$Y^3=bI$。对于 $j=0,1$，
$$
 YXe_j=c\zeta^{-j}e_{j+1},\qquad
 \zeta XYe_j=\zeta c\zeta^{-(j+1)}e_{j+1},
$$
两边相同。对于 $j=2$，前者为 $cb\zeta^{-2}e_0$，后者为 $cb\zeta e_0$，因 $\zeta^{-2}=\zeta$ 也相同。所以 $YX=\zeta XY$ 且显然 $X^3=c^3I$。由 66.2，该矩阵表示实现符号代数的分裂。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

**解。** 令 $F'=k((s_1))((s_2))((s_3))((s_4))$，映射
$$
 t_1\mapsto s_1,\quad t_2\mapsto s_2,\quad
 t_3\mapsto s_3^6,\quad t_4\mapsto s_4.
$$
根据形式 Laurent 级数逐层替换的论证，这是一条域嵌入。第二个符号的第一参数成为 $s_3^6$，所以它在扩张后分裂；第一个符号仍为 $(s_1,s_2)_{6,\zeta}$，其参数具有两个独立赋值方向，由 66.3 的范数障碍知周期仍为六。因此整个张量积的限制类周期为六，原类阶必须为六的倍数。另一方面两原类阶均整除六，所以其和的阶也整除六，二者合并得到原周期恰为六。仅知道两个类的阶为六还不够，因为在阿贝尔群中两个阶六元素可能互为逆，和的阶甚至降为一。因此必须保留一个实际可检验的周期下界，而不能只将两个周期相加或直接取最大值。

</div>

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

**解。** 设两个四元数因子的生成元分别为 $x_1,y_1$ 与 $x_2,y_2$，平方参数为 $(a,b)$ 和 $(a,c)$，每对生成元反交换。取
$$
 X=x_1,\quad Y=y_1y_2,\qquad U=x_1^{-1}x_2,\quad V=y_2.
$$
此时 $X^2=a,Y^2=bc,YX=-XY$，故前一对子生成 $(a,bc)_F$；后一组满足 $U^2=1,V^2=c,VU=-UV$，生成 $(1,c)_F$。两个子代数互相交换：除 $Y$ 与 $U$ 外直接利用不同因子交换即可；对后两者，$y_1$ 穿过 $x_1^{-1}$ 产生负号，$y_2$ 穿过 $x_2$ 也产生负号，抵消后仍交换。所以两子代数的乘法给出从其张量积到原张量代数的非零同态；中心单性使它单射，两边维数均为十六，故为同构。$(1,c)_F$ 因第一参数为平方而分裂，所以
$$
 (a,b)_F\otimes_F(a,c)_F\cong M_2((a,bc)_F).
$$

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

**解。** 由第一参数双线性，
$$
 0=\{1,b\}_m=\{a a^{-1},b\}_m
 =\{a,b\}_m+\{a^{-1},b\}_m,
$$
得到取逆变负。对第二参数，正整数 $h$ 时反复应用乘法到加法的关系，直接得 $\{a,b^h\}_m=h\{a,b\}_m$。$h=0$ 时两边均零；$h<0$ 时先由 $\{a,b^{-1}\}_m=-\{a,b\}_m$，再对正整数 $-h$ 使用公式 得
$$
 \{a,b^h\}_m=(-h)\{a,b^{-1}\}_m=h\{a,b\}_m.
$$
因此关系对全部整数成立。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

**解。** 若 $a=c^m$，则 $t^m-a=\prod_{j=0}^{m-1}(t-c\zeta^j)$，因 $c\ne0$ 且 $\zeta$ 原始，线性因子两两不同。中国剩余定理给
$$
 E\cong\prod_{j=0}^{m-1}F,\qquad
 u\mapsto(u(c\zeta^j))_j.
$$
在该坐标下左乘 $u=(u_0,\ldots,u_{m-1})$ 的线性算子为对角矩阵，故范数是 $\prod_j u_j$。任给 $b\in F^\times$，取 $u=(b,1,\ldots,1)$ 为单位元，即有 $N_{E/F}(u)=b$。由有限分离代数范数判据，$S(a,b)$ 分裂。这个论证不需要把 $E$ 视作一个域，事实上此时 $E$ 一般就是多个域的乘积。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

**解。** 因 $1+\zeta+\zeta^2=0$、$\zeta^3=1$，
$$
 (1-\zeta x)(1-\zeta^2x)
 =1-(\zeta+\zeta^2)x+\zeta^3x^2=1+x+x^2.
$$
再乘 $1-x$ 得 $1-x^3=1-a\ne0$，所以 $1-x$ 可逆。在三维 $F$ 向量空间 $E$ 上取 $X(z)=xz$、$Y(z)=(1-x)\sigma(z)$，其中 $\sigma(x)=\zeta x$。于是 $X^3=a I$，$YX=\zeta XY$；而
$$
 Y^3(z)=(1-x)(1-\zeta x)(1-\zeta^2x)z=(1-a)z.
$$
两个算子给出 $S(a,1-a)$ 到 $\operatorname{End}_F(E)$ 的保单位同态，前者中心单、两者维数同为九，因此它是同构，符号分裂。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

**解。** 由两个参数的双线性，$\{a^2,b^2\}_4=4\{a,b\}_4$。任意次数四符号的 Brauer 类都被四消去（可由第二参数幂次与四次幂参数分裂推出），故结果为零。但参数本身不必为四次幂，例如 $F=\mathbb C(t)$、$a=b=t$，$t^2$ 在 $t$ 进离散赋值下的值为二；任何四次幂的赋值均为四的整数倍，因此 $t^2$ 不是四次幂。即使这样，符号 $\{t^2,t^2\}_4$ 仍为零。

</div>

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

**解。** 双线性给 $0=\{a,1\}=\{a,bb^{-1}\}=\{a,b\}+\{a,b^{-1}\}$，从而取逆变负。又 $2\{a,-1\}=\{a,(-1)^2\}=\{a,1\}=0$。第 68.2 节由 Steinberg 关系证明 $\{a,a\}=\{a,-1\}$；若底域特征二，则 $-1=1$，因此 $\{a,a\}=\{a,1\}=0$ 对所有 $a\ne0$ 均成立。一般特征不能仅凭反对称性推出所有对角符号为零，反对称性只保证它们被二消去。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

**解。** 通常离散赋值满足 $v(t^ru)=r$、$v(t^sw)=s$。由温和剩余定义，
$$
 \partial_v\{t^ru,t^sw\}
 =(-1)^{rs}\overline{(t^ru)^s/(t^sw)^r}
 =(-1)^{rs}u^s w^{-r}\in k^\times.
$$
角分量分别为 $\operatorname{ac}_t(t^ru)=u$ 及 $\operatorname{ac}_t(t^sw)=w$，所以专门化为 $s_t\{t^ru,t^sw\}=\{u,w\}\in K_2^M(k)$。两种计算均适用于任意正、负或零的整数指数。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

**解。** $v(a)=-2$，且 $1-t^{-2}=t^{-2}(t^2-1)$ 的赋值也是负二。两者比值
$$
 a/(1-a)=1/(t^2-1)
$$
是单位，剩余值为 $-1$。因此
$$
 \partial_v\{a,1-a\}
 =(-1)^{(-2)^2}\overline{(a/(1-a))^{-2}}
 =(-1)^4(-1)^{-2}=1.
$$
负赋值时两者同阶，剩余比值之所以是负一，是因为 $1-a$ 的主项来自 $-a$。温和剩余的符号因子与此负号的幂配合，恰使 Steinberg 关系的剩余为一（在特征二中两个负一都等于一，也成立）。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

**解。** 由 68.4 的标准公式，$\partial_v\{u,t\}=u\in k^\times$。若 $\{u,t\}$ 在模 $m$ 群中为零，则由 (68.7)，$u$ 在 $k^\times/(k^\times)^m$ 中必须为单位类，也即是 $m$ 次幂，与假设矛盾。故原符号在模 $m$ 群中非零。反之若 $u=w^m$，双线性直接给 $\{u,t\}=m\{w,t\}$，在模 $m$ 商群中为零。这个双向结论针对第一个参数为系数域单位、第二个参数为均匀化元的特定类。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

**解。** 假设 $c\{t_1,t_2\}+d\{t_3,t_4\}=0$ 于模四 Milnor $K_2$。在最外层 $t_4$ 赋值下，第一个符号的两参数都是单位，所以剩余为一；第二个符号的剩余为 $t_3$。故 $t_3^d$ 必是 $k((t_1))((t_2))((t_3))$ 中的四次幂。对此剩余域再取 $t_3$ 赋值，得到 $4\mid d$，因此第二个模四符号项可删去。剩余关系 $c\{t_1,t_2\}=0$ 先通过 $s_{t_4}$ 专门化到 $k((t_1))((t_2))((t_3))$，再通过 $s_{t_3}$ 到 $k((t_1))((t_2))$；由于 $t_1,t_2$ 都来自相应系数域，两步实际保持该符号。于是对 $t_2$ 取剩余得 $t_1^c$ 为 $k((t_1))$ 的四次幂，取 $t_1$ 赋值即 $4\mid c$。所以任何关系的两个系数均为四的倍数，两个符号生成 $(\mathbb Z/4)^2$ 的一份拷贝。

</div>

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

**解。** 两个多项式在 $\mathbb Q[t]$ 中不可约、均为首一二次，差值 $P-Q=3$ 为非零常数。因此用 (69.3) 得
$$
 \{t^2+1,t^2-2\}
 =\{t^2+1,-3\}-\{t^2-2,-3\}+\{t^2-2,-1\}.
$$
每一项至少有一个常数参数，因而相邻层中不再出现两个同时为二次的参数。此式来自 Steinberg 关系 $\{P/Q,1-P/Q\}=0$，其中 $1-P/Q=-3/Q$，并用 $\{Q,Q\}=\{Q,-1\}$。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

**解。** 多项式相乘及除法为 $t(t+1)=P+(t-1)$，所以商 $q=1$、余式 $h=t-1$，乘积在剩余域中的低次代表为 $t-1$。由 (69.6)，
$$
 \{t,P\}+\{t+1,P\}-\{t-1,P\}
 =-\{t(t+1)/(t-1),-1/(t-1)\}.
$$
右边各参数的不可约因子至多一次，因此整个右式属于 $L_1$，尽管第一个参数分子本身为二次多项式。在 $L_2/L_1$ 中该式变为
$j_P(\bar t)+j_P(\overline{t+1})=j_P(\overline{t-1})$，
恰是剩余域乘法对应目标加法。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

**解。** 在 $t=0$ 处，第一个参数赋值一、第二个为单位（剩余为 $-1$），所以剩余为 $(-1)^{-1}=-1$。在 $t-1=0$ 处，第一参数单位且剩余为一，第二个赋值一，故剩余为一。其他有限位置两个参数均为单位，因此剩余均为一。也可由 Steinberg 关系
$$
 0=\{t,1-t\}=\{t,-1\}+\{t,t-1\}
$$
得到 $\{t,t-1\}=-\{t,-1\}=\{t,-1\}$（由于后者被二消去）。因此原符号实际上可用一个一次不可约参数与常数参数的符号表示。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

**解。** 取单个符号 $z=\{t,t^2+1\}$。在 $P=t^2+1$ 处，第一个参数单位、第二个赋值一，故 $\partial_P z=\bar t$，正是指定的数据。在 $t=0$ 处，第一参数赋值一、第二个单位且剩余为一，故 $\partial_t z=1^{-1}=1$。其他有限位置两个参数均为单位，剩余恒为一。因此该符号直接实现全部所需数据，无需另加低次修正。这说明低次修正只是通用构造，未必每次都非平凡。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

**解。** 由正合列 (69.9)，所有有限剩余平凡意味着 $z$ 必属于常数域的像，所以可写为 $z=i(c)$，$c\in K_2^M(F)$，其中 $i$ 为自然嵌入。专门化满足 $s_t\circ i=\operatorname{id}$，因此 $0=s_t(z)=c$，从而 $z=0$。这一论证只需要选择的专门化在常数域嵌入上取恒等；如果取另一个 $F$ 值有理点的赋值，并选择其均匀化元，常数仍为赋值零单位且其剩余就是自身，故相应的专门化也满足该条件。

</div>

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

**解。** 在 $P=t^2+1$ 处，剩余为 $(\bar t-2)^{-1}\in\mathbb Q[t]/(t^2+1)\cong\mathbb Q(i)$。因为 $N(i-2)=(i-2)(-i-2)=5$，该剩余的域范数为 $1/5$。在 $Q=t-2$ 处，剩余为 $P(2)=5$，其剩余域为 $\mathbb Q$，范数就是五。其他有限位置剩余均为一。无穷处赋值分别为负二、负一，角分量均为一，符号 $(-1)^2=1$，故剩余为一。全部范数积为 $(1/5)\cdot5\cdot1=1$。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

**解。** $P=t^2+2$ 在 $\mathbb Q[t]$ 上不可约。有限非平凡剩余仅在 $P$ 处，值为 $3\in\mathbb Q[t]/(P)$，该域次数二，因此范数 $3^2=9$。在无穷位置，第一个参数赋值零、第二个赋值 $-2$，角分量分别为三和一，故 $\partial_\infty\{3,P\}=3^{-2}=1/9$。二者相乘为一，与互反律一致。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

**解。** 在 $P$ 处，两个参数均赋值一，温和剩余为 $-1$，其从次数 $d$ 的剩余域取范数为 $(-1)^d$。在其他有限位置，两个参数均为单位，剩余平凡。在无穷处，两个参数均赋值 $-d$、角分量均为一，故剩余为 $(-1)^{d^2}=(-1)^d$。当 $d$ 为偶数，两者均为一；当 $d$ 为奇数，两者均为负一（特征二情形正负一相同），两种情况下乘积均为一。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

**解。** 两个有限位置的剩余域均为 $\mathbb Q$，故有限范数积为 $2\cdot3=6$。无穷位置必须取 $1/6$ 才满足互反条件。选择
$$
 z=\{2,t\}+\{3,t-1\}.
$$
第一项只在有限 $t$ 处有剩余二，第二项只在有限 $t-1$ 处有剩余三。无穷处两项分别为 $2^{-1}$ 与 $3^{-1}$，相乘为 $1/6$。这样全部位置恰好得到指定的数据。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

**解。** 设 $a,b\in\{0,1\}$，假定 $a\{2,t\}+b\{3,t-1\}=0$ 在模平方群中成立。在有限 $t$ 处取剩余平方类，得到 $2^a$ 必为有理数平方；因为二不是平方，$a=0$。在有限 $t-1$ 处同样由 $3^b$ 必为平方得 $b=0$。两个符号各自被二消去且不存在非平凡关系，所以生成 $(\mathbb Z/2)^2$ 的一份拷贝。它们的无穷剩余分别为 $2^{-1},3^{-1}$，在平方类群中恰与二、三自己的平方类相同。若某模平方符号类的全部有限剩余平方类都平凡，则按模平方的 Bass–Tate 正合列 (70.6)，它在常数域 $K_2^M(\mathbb Q)/2$ 的自然嵌入像中，而不一定已经为零。

</div>

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

**解。** 交换相邻参数时由次数二的反对称性得到
$$
 \{a,b,c\}=-\{b,a,c\}.
$$
将末尾 $c$ 逐次交换过 $b,a$ 两个参数，恰进行两次带负号的交换，因此
$$
 \{a,b,c\}=-\{a,c,b\}=\{c,a,b\}.
$$
这也体现分次交换性：将一个次数一的元素 $\{c\}$ 与一个次数二的元素 $\{a,b\}$ 交换，符号为 $(-1)^{1\cdot2}=1$，而交换两个次数一元素时符号为负一。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

**解。** 按所采用的均匀化元置末约定，
$$
 \partial_v\{u,\pi,w\}
 =-\partial_v\{u,w,\pi\}
 =-\{\bar u,\bar w\}.
$$
另一方面 $\{\pi,\pi\}=\{\pi,-1\}$，所以
$$
 \partial_v\{u,\pi,\pi\}
 =\partial_v\{u,\pi,-1\}
 =-\partial_v\{u,-1,\pi\}
 =-\{\bar u,-1\}.
$$
最后一个符号被二消去，因为 $2\{\bar u,-1\}=\{\bar u,1\}=0$，所以也可以写成 $\{\bar u,-1\}$。这与扩展代数中 $\epsilon^2=\lambda\epsilon$ 的计算一致。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

**解。** 当 $q=1$，$\epsilon^1=\lambda^0\epsilon$。若 $\epsilon^q=\lambda^{q-1}\epsilon$，利用结合律和 $\epsilon^2=\lambda\epsilon$，
$$
 \epsilon^{q+1}=(\lambda^{q-1}\epsilon)\epsilon
 =\lambda^{q-1}\epsilon^2=\lambda^q\epsilon.
$$
归纳得全部 $q\ge1$。因为 $\Phi_\pi(\{\pi\})=\epsilon$，故 $\Phi_\pi(\{\pi,\pi,\pi\})=\epsilon^3=\lambda^2\epsilon$，其温和边界即 $\lambda^2=\{-1,-1\}$。这也说明多个均匀化元的符号一般不能被简单判为温和边界零。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

**解。** 对于系数域 $K$ 的任意非零元素，在 Laurent 域 $K((t))$ 中其 $t$ 进赋值为零、角分量即元素自身。因此高阶专门化 $s_t$ 与自然嵌入 $i$ 的复合在任意纯符号上为恒等，因纯符号生成群，得到 $s_t\circ i=\operatorname{id}_{K_n^M(K)}$。故 $i$ 是单射。对群同态 $s_t,i$ 同时作模 $m$ 商后，复合恒等关系仍保持，所以模 $m$ 后的嵌入也单射。这里不是直接依赖取商保持单射，而是利用已有左逆保证单射。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

**解。** 用多线性先展开
$$
 \{a,b,h\}=\{u,w,h\}+s\{u,\pi,h\}
        +r\{\pi,w,h\}+rs\{\pi,\pi,h\}.
$$
第一项为全单位符号，边界为零。第二项将 $\pi$ 移到最后需一次交换，其边界为 $-s\{\bar u,\bar h\}$。第三项将 $\pi$ 移过两个单位，符号为正，边界为 $r\{\bar w,\bar h\}$。最后 $\{\pi,\pi,h\}=\{\pi,-1,h\}=\{-1,h,\pi\}$（两次交换为正），所以边界为 $rs\{-1,\bar h\}$。合并得
$$
 \partial_v\{a,b,h\}=
 -s\{\bar u,\bar h\}+r\{\bar w,\bar h\}
       +rs\{-1,\bar h\}.
$$
最后一项也可写成负号，因为 $\{-1,\bar h\}$ 被二消去。这与使用 $\epsilon$ 的乘法直接计算一致。

</div>

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

**解。** $P=t^2+1$ 为不可约二次多项式，其剩余域 $F_P=\mathbb Q[t]/(P)\cong\mathbb Q(i)$。两个参数 $2,t$ 都为 $v_P$ 的单位，最后一个参数 $P$ 是均匀化元。因此
$$
 \partial_P\{2,t,P\}=\{2,\bar t\}\in K_2^M(F_P).
$$
在任一不同于 $P$ 的其他首一不可约二次位置，三个参数均为单位：该多项式不可能整除常数二、一次多项式 $t$ 或与自身不同的二次不可约 $P$。故边界均为零。我们没有凭符号形式进一步断言 $\{2,\bar t\}$ 在该剩余域中非零，这需要另外计算。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

**解。** 令 $R=P-Q$，因二者首一、同次数且不同，$R\ne0$ 且次数严格小于 $\deg P$。第六十九章的等式为
$$
 \{P,Q\}=\{P,-R\}-\{Q,-R\}+\{Q,-1\}.
$$
在此等式前乘 $\{a\}$、后乘 $\{b\}$，由 Milnor K 环乘法得到
$$
 \{a,P,Q,b\}=
 \{a,P,-R,b\}-\{a,Q,-R,b\}+\{a,Q,-1,b\}.
$$
每项最多只含一个次数为 $\deg P$ 的多项式参数，且 $a,b,-1$ 为常数、$R$ 为低次多项式。如果还需要按 (72.3) 的形式，可将 $P$ 或 $Q$ 移至最后，并依据交换次数加入符号。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

**解。** 在 $\mathbb F_5$ 中，非零平方为 $1,4$，非平方为 $2,3$。取 $a=3$，则 $1-a=-2=3$，两者都是非平方。生成元可取 $g=2$，有 $3=g^3$。由 Steinberg 关系得
$$
 0=\{3,1-3\}=\{g^3,g^3\}=9\{g,g\}.
$$
又反对称性保证 $2\{g,g\}=0$，由于九与二互素，得 $\{g,g\}=0$。而乘法群由 $g$ 生成，所以所有符号均为 $\{g,g\}$ 的整数倍，故 $K_2^M(\mathbb F_5)=0$。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

**解。** 由 72.5，
$$
 K_2^M(\mathbb F_2(t))\cong \bigoplus_P\mathbb F_{2^{\deg P}}^\times.
$$
模三后每个因子取其模三商，直和依然直接。次数一的首一不可约多项式是 $t,t+1$，其剩余域乘法群 $\mathbb F_2^\times$ 平凡，故均无非零贡献。次数二唯一首一不可约式为 $t^2+t+1$，乘法群 $\mathbb F_4^\times$ 为三阶循环群，模三后仍为三阶循环群。次数三的两个首一不可约式 $t^3+t+1,t^3+t^2+1$ 的剩余乘法群均为七阶循环群，因三与七互素，乘三在群上为同构，模三商为零。这里只确定了题目指定的低次坐标；由于正合列右端为直和，更高次数因子与它们独立，不会生成混合关系使该三阶因子消失。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

**解。** 取 $n=3$ 应用 (72.7)。常数域 $\mathbb F_q$ 的 $K_3^M$ 为零，每个有限位置的剩余域也是有限域，其 $K_2^M$ 为零。因此正合性给 $K_3^M(\mathbb F_q(t))=0$。但 $n=2$ 时右端变成有限域的 $K_1^M$ 即非零元素的乘法群，它常常不平凡。具体取 $q=2$、$P=t^2+t+1$；该位置剩余域为 $\mathbb F_4$。符号 $\{t,P\}$ 在 $P$ 处的剩余为 $\bar t\in\mathbb F_4^\times$，它满足 $\bar t^2+\bar t+1=0$，故不等于一。于是该二阶符号类非零。这说明次数二与次数三正合列的剩余群具有本质区别。

</div>

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

**解。** 令平方根的常数项为一，写为 $1+At+Bt^2+Ct^3+O(t^4)$。平方后依次得到 $2A=a$、$2B+A^2=b$、$2C+2AB=c$。因为二可逆，取
$$
 A=\frac a2,\qquad B=\frac b2-\frac{a^2}8,\qquad
 C=\frac c2-\frac{ab}4+\frac{a^3}{16}.
$$
每一式代回相应系数方程恰满足等式，且线性首系数二非零确保三个系数唯一。特征二时 $(1+v_1t+\cdots)^2=1+v_1^2t^2+\cdots$，其一次系数总是零，所以 $1+t$ 没有常数项为一的平方根。在特征二若任意 Laurent 级数平方等于 $1+t$，其赋值必须为零，常数项平方等于一，故常数项也为一，仍与一次系数矛盾。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

**解。** 不依赖 $m$，定义 $T=K_*^M(k)[\epsilon;\sigma]/(\epsilon^2-\lambda\epsilon)$，并以第七十一章映射 $\Phi_t$ 从 $K_*^M(k((t)))$ 送到 $T$。常数嵌入配合 $\epsilon\mapsto\{t\}$ 给出右逆 $i$，故每个 $\xi$ 唯一分解为 $i\Phi_t(\xi)+(\xi-i\Phi_t(\xi))$，第二项属于 $\ker\Phi_t$。该核包含所有主单位生成的理想 $I$；商掉 $I$ 后任何次数一符号只由常数符号与 $\{t\}$ 生成，所以 $T\to K_*^M(F)/I$ 满射，并有由 $\Phi_t$ 给出的左逆，于是核恰是 $I$。在次数 $n$ 即得所求三项直和。模 $m$ 后第三项为 $I_n/mI_n$，并非自动为零。

取 $k=\mathbb F_p$、$m=p$、$n=1$，$\{1+t\}$ 映入第三项且不为零。如果它为零模 $p$，则 $1+t=f^p$ 对某个 $f\in k((t))^\times$ 成立。赋值给 $v(f)=0$，恒定系数给 $f$ 的首系数为一，故 $f$ 为主单位。Frobenius 公式表明 $f^p$ 只有 $p$ 的倍数次幂项，与 $1+t$ 的一次系数矛盾。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

**解。** 两个主单位由 (73.2) 有五次根，它们的次数一符号模五为零，故 $\{f\}=\{2\}-3\epsilon$、$\{g\}=\{3\}+2\epsilon$。因五为奇数，$\lambda$ 模五为零。相乘用 $\epsilon\{3\}=-\{3\}\epsilon$ 与 $\epsilon^2=0$ 得
$$
 \{f,g\}=\{2,3\}+(2\{2\}+3\{3\})\epsilon.
$$
常数坐标为 $\{2,3\}\bmod5$，温和剩余坐标为 $\{108\}\bmod5$，因为 $2^2 3^3=108$。这里的第二坐标在 $K_1^M(\mathbb Q)/5=\mathbb Q^\times/(\mathbb Q^\times)^5$ 中非零，因为有理数 $108$ 的素数二赋值为二而非五的倍数。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

**解。** 记 $A=\{a\}$、$B=\{b\}$。交换次数一元素并运用 $\epsilon^2=\bar\lambda\epsilon$ 得
$$
 \epsilon A\epsilon B
 =-A\epsilon^2B=-A\bar\lambda\epsilon B
 =A\bar\lambda B\epsilon.
$$
它的常数坐标为零，剩余为 $\{a,-1,b\}$。另一方面 $\epsilon^4=\bar\lambda^3\epsilon$，这是反复用平方关系以及 $\epsilon\bar\lambda=\bar\lambda\epsilon$ 得到的，所以其常数坐标为零，剩余为 $\{-1,-1,-1\}$。当 $m$ 为奇数，$\bar\lambda=0$，两者均消失；偶数模下不能只根据出现重复的 $t$ 就判断为零。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

**解。** 因 $1+t$ 是主单位，$\epsilon'=\epsilon+\{c\}$。故 $\alpha+\beta\epsilon=(\alpha-\beta\{c\})+\beta\epsilon'$。为直接验证，写 $C=\{c\},A=\{a\},B=\{b\}$。相对 $t'$ 的角分量分别为 $ac^{-r}$、$bc^{-s}$，赋值仍为 $r,s$。原坐标为
$$
 \alpha=AB,\qquad\beta=sA-rB+rs\bar\lambda.
$$
新专门化为
$$
 (A-rC)(B-sC)=AB-sAC+rBC+rsC^2
 =AB-\beta C,
$$
其中 $CB=-BC$，$C^2=C\bar\lambda=-\bar\lambda C$。新剩余则为
$$
 s(A-rC)-r(B-sC)+rs\bar\lambda=\beta.
$$
因此两种计算相同，对任意整数 $r,s$ 均成立。

</div>

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

**解。** 采用复合映射从右向左作用的约定，$P_{\{1,3\}}=\partial_1 s_2\partial_3$，$P_{\{2,3\}}=s_1\partial_2\partial_3$。先作用 $\partial_3$ 得 $b\epsilon_1+c\epsilon_2$，不含 $\epsilon_3$ 的 $a$ 被消去。经 $s_2$ 后只剩 $b\epsilon_1$，再经 $\partial_1$ 得 $b$。另一条路径经 $\partial_2$ 后只剩 $c$，经 $s_1$ 得常数域中的 $c$。两条操作都只剥去当层最右端的均匀化方向，不发生换序。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

**解。** $d=\gcd(7-1,6)=6$，所以次数零、一次、二次、三次、四次的群依次为
$$
 \mathbb Z/6,\quad(\mathbb Z/6)^3,\quad
 (\mathbb Z/6)^3,\quad\mathbb Z/6,\quad0.
$$
基域的乘法群六阶，选生成元对应 $x$，则 $-1$ 对应 $3x$。因此 $\epsilon_1^2\epsilon_2=3x\epsilon_1\epsilon_2$。次数三是由 $x\epsilon_1\epsilon_2$ 生成的六阶循环群，三倍生成元的阶为二。不能因为 $\epsilon_1$ 重复出现就判零。其 $P_{\{1,2\}}$ 坐标恰是基域的 $3x$，也直接验证阶为二。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

**解。** $d=\gcd(4-1,3)=3$，$r=3$，按 (74.5) 各阶群是若干三阶循环群的直和。次数二有 $\binom32+\binom31=6$ 个因子，次数三有 $\binom33+\binom32=4$ 个，次数四有 $\binom34+\binom33=1$ 个，次数五没有因子。故群大小依次为 $3^6=729,3^4=81,3,1$。对 $x\epsilon_1\epsilon_2\epsilon_3$ 连续依次取 $\partial_3,\partial_2,\partial_1$ 得非零的 $x$，从而原元素非零且其阶是三（所有群都被三消去）。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

**解。** 由代数闭基域情形，所有 $\epsilon_i$ 平方为零，标准单项式以严格递增的下标为序。第一式经一次交换得 $-\epsilon_1\epsilon_2\epsilon_3$；第二式也经一次交换得到同一表达，因此二者相等。标准基的这一坐标在 $\mathbb Z/8$ 中为 $-1$，故阶恰为八。展开平方得到
$$
 (\epsilon_1+3\epsilon_2)^2
 =\epsilon_1^2+3(\epsilon_1\epsilon_2+\epsilon_2\epsilon_1)+9\epsilon_2^2=0.
$$
这使用的是外代数中平方零以及反对称两条性质，而不是把整数三误作零。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

**解。** 模二实基域中 $\lambda=x$，且 $\epsilon_i^2=x\epsilon_i$。有 $\epsilon_1^3=x^2\epsilon_1$，$\epsilon_2^2=x\epsilon_2$，故
$$
 \epsilon_1^3\epsilon_2^2=x^3\epsilon_1\epsilon_2.
$$
其 $\partial_1\partial_2$ 坐标为 $x^3$，符号映射将它送为 $\mathbb F_2[X]$ 中的 $X^3$，因此非零。由 (74.2) 的四个子集，次数五的完整基为
$$
 x^5,\quad x^4\epsilon_1,\quad x^4\epsilon_2,\quad
 x^3\epsilon_1\epsilon_2.
$$
各系数可分别由 $s_1s_2,\partial_1s_2,s_1\partial_2,\partial_1\partial_2$ 独立读出，故维数精确为四。

</div>

## 第七十五章

[返回本章习题](75_gabriel_theorem_and_dynkin_quivers.md#习题)

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

**练习 75.1 解答。** 两条箭给出
$$
E=\begin{pmatrix}1&0&0\\-1&1&0\\0&-1&1\end{pmatrix}.
$$
依次反射顶点 $1,2,3$ 时，三个新坐标满足 $y_1=-x_1+x_2$，$y_2=-x_2+y_1+x_3$，$y_3=-x_3+y_2$。因此
$$
C=\begin{pmatrix}-1&1&0\\-1&0&1\\-1&0&0\end{pmatrix},
\qquad
\begin{aligned}
C(x)&=(x_2-x_1,\ x_3-x_1,\ -x_1),\\
C^2(x)&=(x_3-x_2,\ -x_2,\ x_1-x_2),\\
C^3(x)&=(-x_3,\ x_1-x_3,\ x_2-x_3),\\
C^4(x)&=(x_1,x_2,x_3).
\end{aligned}
$$
前两次幂都不等于恒等，且阶整除 $4$，故阶为 $4$。将 $x,C(x),C^2(x),C^3(x)$ 相加，三个坐标均为零。对 $d=(1,1,0)$，反射顶点 $1$ 得 $s_1d=(0,1,0)=e_2$；接着在顶点 $2$ 作形式反射得 $-e_2$，这是第一处负坐标。变负之前的表示是箭图 $1\to2\leftarrow3$ 上的 $S_2$。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

**练习 75.2 解答。** 臂长 $(1,2,4)$ 对应 $E_8$，倒数和为 $1/2+1/3+1/5=31/30>1$，由 (75.5) 正定。臂长 $(1,2,5)$ 的倒数和为 $1/2+1/3+1/6=1$。取中心为 $6$，三臂依次取 $(3),(4,2),(5,4,3,2,1)$，每条臂到外加的零点都按相同步长下降。坐标平方和是
$$
36+9+(16+4)+(25+16+9+4+1)=120.
$$
边两端的乘积和为 $18+(24+8)+(30+20+12+6+2)=120$，所以 $q=0$。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

**练习 75.3 解答。** 有 $q=c^2+\sum_{i=1}^3(x_i^2-cx_i)$。当 $c=0$，恰有一个叶点取 $1$，共 $3$ 个向量。当 $c=1$，$q=1+\sum_i x_i(x_i-1)$，每项非负，故每个 $x_i$ 可独立地取 $0$ 或 $1$，共 $8$ 个。当 $c=2$，$q=1+\sum_i(x_i-1)^2$，只有 $(1,1,1,2)$。最后，完成平方给出
$$
q=\sum_{i=1}^3 (x_i-c/2)^2+c^2/4.
$$
若 $c\ge3$，则 $q\ge9/4>1$。合计 $3+8+1=12$ 个向量。由定理 75.1，每种方向都恰有 $12$ 个非零不可分解同构类。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

**练习 75.4 解答。** 箭交换式要求中心端同态保持前三支箭的像线。保持前两条线给出对角矩阵，保持第三条线使两个对角元相等，故中心端同态是标量。四条箭都非零，所以四个叶点的端同态也必须取该标量。端同态环为 $k$，任何非平凡直和分解都会给出非平凡幂等投影，故表示不可分解。

若参数为 $\lambda$ 和 $\mu$ 的表示彼此同构，中心换基仍须保持共同的前三条像线，因此是非零标量矩阵。它只能把第四条像线送回自己。$(1,\lambda)$、$(1,\mu)$ 张成同一条线时，比较首坐标使比例为 $1$，从而 $\lambda=\mu$。这个维数向量在中心取 $2$、四个叶点各取 $1$，所以 $q=4+4-4\cdot2=0$。无限域提供无限多个参数。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

**练习 75.5 解答。** 对 $(g_1,g_2)\in(k^\times)^2$，新箭为 $(g_2a/g_1,g_2b/g_1)$。同乘 $g_1^{-1}$ 可把换基写成 $(1,t)$，其中只剩一个参数 $t\in k^\times$。非零 $(a,b)$ 的轨道是 $\{(ta,tb):t\in k^\times\}$。令 $X,Y$ 分别为两箭的坐标，非零多项式 $bX-aY$ 在整条轨道上为零。两箭皆零的轨道是 $\{(0,0)\}$，可用多项式 $X$。若轨道有限，把各轨道对应的非零多项式相乘就得到非零多项式，但它在整个 $k^2$ 恒为零，这与 $k$ 是无限域矛盾。

</div>
