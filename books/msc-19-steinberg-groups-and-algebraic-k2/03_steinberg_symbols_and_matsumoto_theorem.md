# 第三章　对角提升、Steinberg 符号与 Matsumoto 定理

两个对角矩阵在初等群中交换，选出它们在 Steinberg 群中的提升后，交换子会落进中央核。这个核中的元素不依赖提升的选择，却可以保留原来在矩阵群里看不见的信息。把两个对角矩阵的非平凡项都取成 $-1$，得到的就是一个可以用实数的正负号检出的整数类。从矩阵提升走到这一检验，需要域上的符号呈示。

## 3.1　从两个初等位置作出对角矩阵

沿用[第一章](01_elementary_matrices_and_stable_steinberg_groups.md)的稳定群及交换子约定。本章令 $R$ 为交换有幺环，以 $R^\times$ 表示单位群。对 $u\in R^\times$、$i\ne j$，在 $\operatorname{St}(R)$ 内置
$$
w_{ij}(u)=x_{ij}(u)x_{ji}(-u^{-1})x_{ij}(u),\qquad
h_{ij}(u)=w_{ij}(u)w_{ij}(-1).
\tag{3.1}
$$
按 $(i,j)$ 的顺序看对应的二阶块，直接有
$$
\begin{pmatrix}1&u\\0&1\end{pmatrix}
\begin{pmatrix}1&0\\-u^{-1}&1\end{pmatrix}
\begin{pmatrix}1&u\\0&1\end{pmatrix}
=
\begin{pmatrix}0&u\\-u^{-1}&0\end{pmatrix}.
$$
因此 $\pi(w_{ij}(u))$ 的这个块是右端矩阵，$\pi(h_{ij}(u))$ 的这个块为 $\operatorname{diag}(u,u^{-1})$。其它位置保持单位矩阵。记这个对角矩阵为 $D_{ij}(u)$。

对 $a,b\in R^\times$，定义**对角交换子**
$$
c_R(a,b)=[h_{12}(a),h_{13}(b)].
\tag{3.2}
$$
因为 $D_{12}(a)$、$D_{13}(b)$ 交换，$c_R(a,b)\in K_2(R)$。换取相同对角矩阵的任意其它提升，交换子不变，因为 $\ker\pi$ 居中。

**命题 3.1（对角交换子的双线性）。** 对任意 $a,a',b,b'\in R^\times$，有
$$
c_R(aa',b)=c_R(a,b)c_R(a',b),\qquad
c_R(a,bb')=c_R(a,b)c_R(a,b').
\tag{3.3}
$$
若 $\varphi:R\to S$ 是交换有幺环同态，则 $K_2(\varphi)$ 把 $c_R(a,b)$ 送到 $c_S(\varphi(a),\varphi(b))$。

**证明。** $D_{12}(aa')=D_{12}(a)D_{12}(a')$，故 $h_{12}(a)h_{12}(a')$ 是可以用于求 $c_R(aa',b)$ 的一个提升。同理 $h_{13}(b)h_{13}(b')$ 可用来求 $c_R(a,bb')$。用交换子恒等式
$$
[uv,w]=u[v,w]u^{-1}[u,w],\qquad
[u,vw]=[u,v]\,v[u,w]v^{-1}
$$
展开。这里涉及的各个对角交换子都在中央核中，所以共轭不改变它们，且它们可以交换次序。这给出 (3.3)。最后，系数映射把 $x_{ij}(r)$ 送到 $x_{ij}(\varphi(r))$，并使单位的逆映成像的逆。直接代入 (3.1)、(3.2) 可核实所述自然性。$\square$

## 3.2　域上的符号呈示

对交换域 $F$，把 $F^\times$ 视为阿贝尔群，定义
$$
K_2^M(F)=
\frac{F^\times\otimes_{\mathbb Z} F^\times}
{\langle a\otimes(1-a):a\in F\setminus\{0,1\}\rangle}.
\tag{3.4}
$$
以 $\{a,b\}_M$ 记 $a\otimes b$ 的商类，它用加法记号。这个群只由域的乘法群及域中 $a$ 与 $1-a$ 的关系给出。要把它与矩阵扩张的核比较，还需要知道哪些对角交换子生成了整个核，以及它们满足哪些关系。

**外部输入定理 3.2（Matsumoto）。** 对任意交换域 $F$，有自然同构
$$
K_2^M(F)\ \longrightarrow\ K_2(F),\qquad
\{a,b\}_M\longmapsto c_F(a,b).
\tag{3.5}
$$
以乘法记号表示右端，定理说 $c_F(a,b)$ 生成 $K_2(F)$，呈示关系由双线性与 $c_F(a,1-a)=1$ 给出，其中 $a\ne0,1$。本书使用的对角交换子与 Weibel 第 III 章 §5.10 的定义一致。该章定理 6.1 给出这些关系的充分性及呈示，证明可见 Milnor《Introduction to Algebraic K-Theory》§12。[Weibel 定理 6.1](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.III.pdf#page=48) · [Milnor §12](https://www.jstor.org/stable/j.ctt1b9x0xv)

自然性也可从生成元读出：域同态 $F\to L$ 一方面逐个系数改变 $\{a,b\}_M$，另一方面按命题 3.1 改变 $c_F(a,b)$，所以两条路径在全部生成元上一致。比如对 $\mathbb F_2$，单位群只有 $1$，从 (3.4) 得 $K_2(\mathbb F_2)$ 平凡。这里用的是稳定核，第一章双指标的试验呈示属于另一个层次。

## 3.3　从实数的符号检测一个整数类

**例题 3.3（整数环上的一个非平凡二阶类）。** 记
$$
\eta:\mathbb R^\times\to\mathbb F_2,\qquad
\eta(a)=
\begin{cases}
0,&a>0,\\
1,&a<0.
\end{cases}
$$
$\eta$ 把实数的乘法变为模二的加法。因此 $(a,b)\mapsto(-1)^{\eta(a)\eta(b)}$ 在两个参数上分别是到 $\{1,-1\}$ 的群同态。若 $a\ne0,1$，$a$ 与 $1-a$ 中至少一个为正，故这对参数的值为 $1$。由 (3.4)、(3.5)，存在群同态
$$
\epsilon:K_2(\mathbb R)\longrightarrow\{1,-1\},\qquad
\epsilon(c_{\mathbb R}(a,b))=(-1)^{\eta(a)\eta(b)}.
$$
特别地，$\epsilon(c_{\mathbb R}(-1,-1))=-1$。

在整数环中，$-1$ 是单位，所以
$$
\xi=c_{\mathbb Z}(-1,-1)
 = [h_{12}(-1),h_{13}(-1)]
 \in K_2(\mathbb Z)
$$
已有定义。有幺嵌入 $\mathbb Z\hookrightarrow\mathbb R$ 诱导的 $K_2$ 同态把它送到 $c_{\mathbb R}(-1,-1)$，由上面的检测知 $\xi\ne1$。另一方面，双线性给
$$
\xi^2=c_{\mathbb Z}((-1)^2,-1)=c_{\mathbb Z}(1,-1)=1 .
$$
还可直接从提升看出这一步：$h_{12}(-1)^2$ 的矩阵像是单位，因此它居中，而 $\xi$ 本身也居中，于是 $[h_{12}(-1)^2,h_{13}(-1)]=\xi^2=1$。这给出 $K_2(\mathbb Z)$ 中一个由具体矩阵提升检验出的二阶循环子群。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（手算两个对角提升）。** 在 $\mathbb Q$ 上，逐次计算 $\pi(w_{12}(2))$、$\pi(h_{12}(2))$ 和 $\pi(h_{13}(3))$ 在前三个坐标上的矩阵。算出后两者相乘的对角项及其矩阵交换子，从而判定 $[h_{12}(2),h_{13}(3)]$ 是否属于稳定核。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（两个参数的单位与倒数）。** 在任意交换有幺环上，对 $a,b\in R^\times$，证明 $c_R(1,b)=c_R(a,1)=1$、$c_R(a^{-1},b)=c_R(a,b)^{-1}$。再求 $c_R(-1,b)^2$。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（从 Steinberg 消去推出反对称）。** 在任意域 $F$ 上使用定理 3.2，证明 $c_F(a,-a)=1$ 对每个 $a\in F^\times$ 成立，再推出 $c_F(a,b)c_F(b,a)=1$。对 $a\ne1$，可比较 $1-a$ 和 $1-a^{-1}$。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（哪些类被实数符号检测到）。** 用 §3.3 的同态 $\epsilon$ 计算 $c_{\mathbb R}(-2,-3)$、$c_{\mathbb R}(-2,3)$ 和 $c_{\mathbb R}(2,-3)$ 的像。指出其中哪些计算证明了对应类非平凡。再取一个第一参数为正、第二参数与它相加为一的实数例子，说明定理 3.2 在这种情形能给出比符号检验更直接的结论。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（穿过有理数域）。** 考察 $\mathbb Z\hookrightarrow\mathbb Q\hookrightarrow\mathbb R$。追踪例题 3.3 的 $\xi$ 在两个域的 $K_2$ 中分别送到哪个符号，并证明它们的阶都为二。由此判断这两个映射在所述二阶子群上的限制是否为单射。

</div>
