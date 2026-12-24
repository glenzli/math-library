# 第三十三章　把局部见证沿着映射搬过去，哪些还能来回传递

连续函数的平方根常常可以在很小的开集上选取，却未必能绕圆一圈后仍合成同一个连续函数。因此“每处能找到一个原像”和“有一个覆盖全域的原像”是两项不同要求。下面把这一区别写成子层间的两个量词，同时回答换一份基底参数以后，原来取得的见证条件是否变化。

## 33.1 沿一份参数检查局部原像

沿用[第三十二章](32_sheaf_forcing_and_open_truth_values.md)的层。层映射 $f:F\to G$ 给每个开集一个函数 $f_U:F(U)\to G(U)$，并与限制相容。若 $B\subseteq G$ 是子层，逆像子层 $f^*B$ 由
$$
 a\in(f^*B)(U)\quad\Longleftrightarrow\quad f_U(a)\in B(U)
 \tag{33.1}
$$
定义。对 $A\subseteq F$ 定义两个 $G$ 的子层。固定一份基底截面 $g\in G(U)$：
$$
\begin{aligned}
 g\in(\exists_f A)(U)
 &\quad\Longleftrightarrow\quad
  \exists (V_i)_i\text{ 开覆盖 }U,\
  \forall i\ \exists a_i\in A(V_i): f_{V_i}(a_i)=g|_{V_i},\\
 g\in(\forall_f A)(U)
 &\quad\Longleftrightarrow\quad
  \forall V\subseteq U\text{ 开},\ \forall a\in F(V),\
      f_V(a)=g|_V\Longrightarrow a\in A(V).
\end{aligned}
\tag{33.2}
$$
它们确实是子层。限制保留局部原像与全称检查。对存在式，覆盖上的局部覆盖合起来仍是覆盖；对全称式，在子开集 $V$ 里任取一个实际原像 $a$，将它限制到与给定覆盖各块的交，可知每个限制都在 $A$，再用 $A$ 的局部成员性质，得 $a\in A(V)$。不需要把不同块的存在见证相互拼接。

**命题 33.1。** 按子层包含排序，$\exists_f$ 左伴随 $f^*$，$f^*$ 右侧的伴随为 $\forall_f$，即
$$
 \exists_f A\subseteq B\ \Longleftrightarrow\ A\subseteq f^*B,
 \qquad
 f^*B\subseteq A\ \Longleftrightarrow\ B\subseteq\forall_f A.
 \tag{33.3}
$$

**证明。** 第一式，若 $\exists_f A\subseteq B$，任何 $a\in A(U)$ 自身就是 $f_U(a)$ 的一个局部原像，给 $A\subseteq f^*B$。反之若所有这样的像都属于 $B$，那么对 $\exists_f A$ 的一个截面，在见证覆盖上每块都属于 $B$，所以全截面属于 $B$。第二式，若 $f^*B\subseteq A$，给定 $g\in B(U)$，它在任意 $V\subseteq U$ 的限制仍在 $B$，于是所有落在该限制上的原像都在 $A(V)$，给 $g\in(\forall_f A)(U)$。反向若 $a\in(f^*B)(U)$，将 (33.2) 用在 $g=f_U(a)\in B(U)$，并选全域 $V=U$ 和原像 $a$，就得 $a\in A(U)$。$\square$

## 33.2 拉回只改变参数，不改变被检验的原像

给定层映射 $h:G'\to G$，逐开集构造拉回 $F'=F\times_G G'$：
$$
 F'(V)=\{(a,b): a\in F(V),\ b\in G'(V),\ f_V(a)=h_V(b)\}.
 \tag{33.4}
$$
限制和拼接按两个分量进行；等式在覆盖上成立就能拼回，所以它是层。记 $k:F'\to F$、$f':F'\to G'$ 为投影。

**定理 33.2（拉回与量词）。** 对每个子层 $A\subseteq F$，有
$$
 h^*(\exists_f A)=\exists_{f'}(k^*A),\qquad
 h^*(\forall_f A)=\forall_{f'}(k^*A).
 \tag{33.5}
$$
此外若 $B\subseteq G$，有
$$
 \exists_f(A\cap f^*B)=(\exists_f A)\cap B .
 \tag{33.6}
$$

**证明。** 对 (33.5)，固定任意 $U$ 上的基底参数 $g'\in G'(U)$。保持某个 $V\subseteq U$ 固定，落在 $g'|_V$ 上的 $F'$ 原像恰是那些 $(a,g'|_V)$，其中 $f_V(a)=h_V(g'|_V)=(h_U(g'))|_V$。这个对应将 $a\in A(V)$ 等价地换成 $(a,g'|_V)\in(k^*A)(V)$。因此存在式的每一份覆盖及每块见证都能来回换写，全称式所检查的各个 $V$ 与各个实际原像也一一对应。没有假定参数 $g'$ 可以从别的开集延伸。

对 (33.6)，若一份局部原像属于 $A\cap f^*B$，其像在每块都在 $B$；这些像正是给定 $g$ 的限制，故 $g$ 属于 $B$ 并且属于 $\exists_f A$。反之若 $g$ 同时属于 $\exists_f A$ 与 $B$，在任一原像覆盖上，落在 $g|_{V_i}$ 的 $A$-见证自动属于 $f^*B$，即给左侧见证。$\square$

## 33.3 圆周的一次绕行，不能拼出全局平方根

取 $X=S^1=\{z\in\mathbb C:|z|=1\}$，令 $F=G$ 为取值于 $S^1$ 的连续函数层，$f(s)=s^2$。任何局部连续截面 $g\in G(U)$，在每个点附近的像可以缩在一小段开圆弧里。圆弧上可选连续的角度参数，再取它的一半，就给出该邻域上的平方根。因此 $\exists_f F=G$。

但 $X$ 上的截面 $g(z)=z$ 没有全局平方根。若 $s$ 是一个，把它沿 $z(t)=e^{2\pi it}$（$t\in[0,1]$）拉回，函数
$$
 r(t)=s(z(t))e^{-\pi it}
$$
连续，且 $r(t)^2=1$。连通区间到 $\{1,-1\}$ 的连续函数常值，所以 $s(z(1))=-s(z(0))$。可是 $z(1)=z(0)$，矛盾。这说明同一层映射的局部像可以等于整个目标层，而其全域截面函数却不是满射。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1** 设 $f:F\to 1$ 是到终端层的映射。证明 $1$ 中子层 $\forall_f\varnothing$ 的真值开集，是 $F$ 具有局部截面之处的补集的内部。写清这里的 $\varnothing$ 指的是初始子层：它在非空开集上没有截面，在空集上仍有唯一截面。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2** 对 $m\ge2$、整数 $k$，考虑 $s(z)^m=z^k$，$z\in S^1$。证明它可以在任意点附近求连续根，但有全局连续根恰当 $m$ 整除 $k$。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3** 对开集 $V\subseteq U\subseteq X$，令 $A=1_V\subseteq F=1_U$，其中 $1_O(W)$ 在 $W\subseteq O$ 时为单点，在其他开集时为空。对 $f:F\to1$，逐项计算 $\exists_f A$ 与 $\forall_f A$ 对应的两个真值开集。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4** 在单点空间上，取 $F$ 在该点有两个元素，$f:F\to1$。用两个互补的单点子层 $A,B$，证明 $\exists_f$ 一般不保交，$\forall_f$ 一般不保并，即使此处不涉及非平凡的开覆盖。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5** 固定 $x\in X$，截面的芽由“在 $x$ 的某个小邻域上相等”取等价类。证明给定 $f:F\to G$，子层 $\exists_f F$ 在 $x$ 的芽集正是诱导映射 $f_x:F_x\to G_x$ 的像。再用圆周例区分“每个 $f_x$ 满射”与“全域截面映射满射”。

</div>

[查看本章题解](SOLUTIONS.md#第三十三章)
