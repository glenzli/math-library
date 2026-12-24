# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解**

$w$ 的第一个分量虽为 $2$，但 $B$ 的第一列是零向量。第二个分量为零，故只有第三列和第四列有贡献：

$$
b=Bw=3\begin{pmatrix}1\\1\\1\end{pmatrix}
+\begin{pmatrix}-1\\1\\3\end{pmatrix}
=\begin{pmatrix}2\\4\\6\end{pmatrix}.
$$

第一列没有可用的主元。第二列有非零元素，交换 $R_1$ 和 $R_2$，把其中一个移到第一行：

$$
\left[\begin{array}{rrrr|r}
0&0&1&-1&2\\
0&2&1&1&4\\
0&4&1&3&6
\end{array}\right]
\longrightarrow
\left[\begin{array}{rrrr|r}
0&2&1&1&4\\
0&0&1&-1&2\\
0&4&1&3&6
\end{array}\right].
$$

作 $R_3\leftarrow R_3-2R_1$，第三行变为 $[0\ 0\ {-1}\ 1\mid -2]$。再作 $R_3\leftarrow R_3+R_2$，第三行变成零行。于是剩下的两条等式为

$$
2x_2+x_3+x_4=4,\qquad x_3-x_4=2.
$$

主元列为第二列和第三列，自由变量为 $x_1,x_4$。取 $x_1=s,\ x_4=t$，回代得 $x_3=2+t$，继而 $x_2=(4-(2+t)-t)/2=1-t$。全部解为

$$
x=(s,\ 1-t,\ 2+t,\ t)^{\mathsf T},\qquad s,t\in\mathbb R.
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解**

第二行减去第一行的两倍，得到与原方程组同解的系统

$$
x_1+x_2=2,\qquad \lambda x_2=\mu.
$$

- 若 $\lambda\ne 0$，第二式唯一地确定 $x_2=\mu/\lambda$，第一式再唯一地确定 $x_1=2-\mu/\lambda$。解集为 $\{(2-\mu/\lambda,\ \mu/\lambda)^{\mathsf T}\}$。
- 若 $\lambda=0$ 且 $\mu\ne 0$，第二式是矛盾 $0=\mu$，解集为空。
- 若 $\lambda=0$ 且 $\mu=0$，第二式是 $0=0$，不增加限制。令 $x_2=t$，解集为 $\{(2-t,\ t)^{\mathsf T}:t\in\mathbb R\}$，有无穷多个解。

只有在第一种情形中才能除以 $\lambda$；若在分类之前就除，会遗漏后两种情形。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解**

不一定保持解集。例如 $1x_1+0x_2=1$ 交换两列后变为 $0x_1+1x_2=1$。向量 $(1,0)^{\mathsf T}$ 满足原方程，但不满足新方程。

一般地，记交换两列后的矩阵为 $A'$，令 $Tx$ 表示把向量 $x$ 的前两个分量对调、其余分量原样保留后得到的向量。对每个 $x\in\mathbb R^n$，在 $A'x$ 的列组合中，原来第一列乘的是 $x_2$，原来第二列乘的是 $x_1$，其他列所乘的系数没变。因此 $A'x=A(Tx)$。所以 $x$ 是新方程组的解，当且仅当 $Tx$ 是原方程组的解。

由于对调两次恢复原向量，若原解集为 $S$，新解集便恰好是 $\{Tu:u\in S\}$。交换列可以配合重新排列未知量使用，但如果仍按原顺序读坐标，就不能把新、旧解集直接等同。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解**

把自由变量全取为零，对给定的阶梯形回代，得到特解 $p$。为求齐次解，对 $[A\mid 0_m]$ 照用原来那一串行变换，包括每一步已选定的数乘或相加倍数。每步在系数部分的作用和原来相同，而右端始终为零。因此所得阶梯形的系数部分和原来相同，齐次方程组的自由下标仍是 $F$。

对每个 $j\in F$，在这个齐次系统中把第 $j$ 个分量指定为 $1$，把其他自由分量都指定为 $0$，回代所得的唯一解记为 $v_j$。于是对任意一组实数 $t_j$，有

$$
A\left(p+\sum_{j\in F}t_jv_j\right)
=Ap+\sum_{j\in F}t_jAv_j=b.
$$

在这个解里，第 $j$ 个自由分量恰为 $t_j$：$p$ 在该分量为零，只有 $v_j$ 在该分量为 $1$，其他 $v_k$ 都为零。

反过来，给定任意一个解 $x$，令 $t_j=x_j$（$j\in F$）。上述构造给出的解与 $x$ 在所有自由分量上相同，回代的唯一性保证它们相等。参数也只能取这些值，因为可以直接从解的自由分量读出。若 $F$ 为空，和式取为 $0_n$，回代不需要指定任何参数，唯一的解就是 $p$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解**

取方程组

$$
2x_1-x_2=2,\qquad x_3-x_1=-2.
$$

代入 $(1+s,2s,-1+s)^{\mathsf T}$，第一式的左端为 $2(1+s)-2s=2$，第二式的左端为 $(-1+s)-(1+s)=-2$，故 $L$ 中每个向量都是解。反过来，若 $x$ 是解，取 $s=x_1-1$，由第一式得 $x_2=2s$，由第二式得 $x_3=x_1-2=-1+s$，故 $x\in L$。

考虑任意一条关于 $x_1,x_2,x_3$ 的线性方程。若三个系数全为零，其解集或者为空，或者是整个 $\mathbb R^3$。而 $L$ 含有 $(1,0,-1)^{\mathsf T}$，不含 $0_3$，所以这两种解集都不是 $L$。

若至少一个系数非零，这条方程有一个主元和两个自由变量。固定其中一个自由变量，再给另一个自由变量取两个不同的值，就得到两个不同的解，并且它们在被固定的坐标上相同。但在 $L$ 中，任意一个坐标的值都能唯一确定 $s$：三个坐标分别是 $1+s,2s,-1+s$，其中 $s$ 的系数均非零。因此 $L$ 中两个不同的向量不可能有任何一个对应坐标相同。矛盾，故一条线性方程不能以 $L$ 为解集。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1** 在 $P_2$ 中，加法和数乘在三个系数上逐项进行。对 $p=a+bt+ct^2$，条件 $p(1)=0$ 等价于 $a=-b-c$，也就是
$$
p=b(t-1)+c(t^2-1).
$$
反过来，右边的任意组合在 $t=1$ 时都为零。因此 $U=\operatorname{span}(t-1,t^2-1)$，是子空间。若右边是零多项式，比较 $t$ 和 $t^2$ 的系数，得到 $b=c=0$，所以 $(t-1,t^2-1)$ 是一组基，$\dim U=2$。

$F$ 不是子空间。$t^2$ 和 $t-t^2$ 都恰为二次，但它们的和 $t$ 不是零多项式，也不是二次多项式。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2** 组合 $au+bv=(a,a+b,b)$ 的首、末坐标分别给出 $a,b$，所以 $(u,v)$ 无关，其张成空间恰为满足 $y=x+z$ 的向量 $(x,y,z)$ 所成的平面。因此 $w_\lambda$ 在此平面上当且仅当 $\lambda=2$。

当 $\lambda=2$ 时，$w_\lambda=u+v$，所求基为 $(u,v)$，维数为 $2$。取 $e_2=(0,1,0)$，它不在平面上，因而添入后仍无关。又有
$$
(x,y,z)=xu+zv+(y-x-z)e_2,
$$
所以 $(u,v,e_2)$ 是 $\mathbb R^3$ 的一组基。

当 $\lambda\ne2$ 时，$w_\lambda$ 不在 $(u,v)$ 的张成中，添入后仍无关。故 $(u,v,w_\lambda)$ 是它们的张成空间的一组基，维数为 $3$。它们也张成 $\mathbb R^3$：否则按基的延拓命题还能添入向量，得到长度大于 $3$ 的无关表，与长度比较矛盾。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3** 各输出坐标都是输入坐标的固定线性组合，故 $T$ 线性。第三个输出坐标等于第一个的两倍加上第二个，因此 $w\ne2u+v$ 时无解。若 $w=2u+v$，令 $x_2=s$、$x_4=t$。由前两个坐标的方程，$x_1=u-2s+t$、$x_3=v-s-t$，而第三个坐标的方程随即满足。故全部解为
$$
x=(u-2s+t,\ s,\ v-s-t,\ t),\qquad s,t\in\mathbb R.
$$

令 $u=v=w=0$，得到核的一组生成向量 $(-2,1,-1,0)$、$(1,0,-1,1)$。它们的组合的第二、第四个坐标正是两个系数，故两向量无关，是核的一组基，零化度为 $2$。

由解的存在条件，像恰为所有 $(u,v,2u+v)$ 组成的平面。它由 $(1,0,2)$、$(0,1,1)$ 张成，两向量线性无关，因为零组合的前两个坐标分别迫使两个系数为零。所以这是一组像的基，秩为 $2$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4** 记 $p_1=1+t+t^2$、$p_2=1+t$、$p_3=t+t^2$。由恒等式
$$
1=p_1-p_3,\qquad t=p_2+p_3-p_1,\qquad t^2=p_1-p_2
$$
可知，若 $L$ 存在，线性性迫使 $L(1)=(0,-1)$、$L(t)=(1,1)$、$L(t^2)=(-1,0)$。因此对于任意 $a,b,c\in\mathbb R$，只能有
$$
L(a+bt+ct^2)=(b-c,\ b-a).
$$
反过来，这个公式定义的映射是线性的，因为每个输出坐标都是输入系数的固定线性组合。把 $p_1,p_2,p_3$ 代入，依次得到 $(0,0),(1,0),(0,1)$，所以它确实满足要求，且是唯一的。

输出为零恰好要求 $b=c$、$b=a$，故 $\ker L=\operatorname{span}(1+t+t^2)$，维数为 $1$。像包含 $(1,0),(0,1)$，且本身是子空间，所以 $\operatorname{im}L=\mathbb R^2$，维数为 $2$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5** 两个集合都含 $0_V$。对 $U\cap W$ 中的两个向量作线性组合，结果既属于 $U$ 又属于 $W$，故仍在交集中。对 $U+W$ 中的两个向量 $u+w$、$u'+w'$ 和实系数 $a,b$，有
$$
a(u+w)+b(u'+w')=(au+bu')+(aw+bw')\in U+W,
$$
因为右边两项分别属于 $U$ 和 $W$。由子空间判据，二者都是子空间。

取 $U\cap W$ 的一组基 $(z_1,\ldots,z_r)$。将它分别延拓为 $U$ 的基 $(z_1,\ldots,z_r,u_1,\ldots,u_p)$ 和 $W$ 的基 $(z_1,\ldots,z_r,w_1,\ldots,w_q)$。把 $z$、$u$、$w$ 三段合成一张表，就能张成 $U+W$：任意 $u+w$ 都可分别展开 $u$ 和 $w$，再合并共同的 $z_i$ 项。

若这张表有零组合 $\sum_i a_i z_i+\sum_j b_j u_j+\sum_\ell c_\ell w_\ell=0_V$，则 $\sum_\ell c_\ell w_\ell$ 等于前两段之和的相反向量，因而属于 $U$；同时它属于 $W$。所以它是交集基向量 $z_i$ 的组合。在 $W$ 的基中比较这两种表示，得每个 $c_\ell=0$。剩下的是 $U$ 的基的零组合，故每个 $a_i,b_j$ 也为零。这就证明了合成的表是一组基，任一段为空时也按空和作同样计算。因此
$$
\dim(U+W)=r+p+q=(r+p)+(r+q)-r
=\dim U+\dim W-\dim(U\cap W).
$$

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解**

比较两个分量，方程 $(x,y)=av_1+bv_2$ 等价于 $a+b=x$、$a+2b=y$，其唯一解为 $a=2x-y$、$b=y-x$。所以 $(v_1,v_2)$ 是一组基，指定这两个向量的像恰好确定一个线性映射。由线性性，
$$
T(x,y)=(2x-y)(2,0)+(y-x)(1,1)=(3x-y,y-x).
$$
取两个标准基向量的像作为列，得标准基下的矩阵
$$
\begin{pmatrix}3&-1\\-1&1\end{pmatrix}.
$$
不能加上所给的第三项要求。因为 $(2,3)=v_1+v_2$，它的像必须是 $(2,0)+(1,1)=(3,1)$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解**

记题给的两个矩阵分别为 $A,B$。$A$ 的输出是 $\mathcal F$ 坐标，而 $B$ 的输入需要 $\mathcal E$ 坐标，所以中间必须插入
$$
P_{\mathcal E\leftarrow\mathcal F}=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
$$
它的两列分别是 $e_1+e_2$ 和 $e_2$ 的标准坐标。由此
$$
[S\circ T]_{\mathcal E\leftarrow\mathcal E}
=B P_{\mathcal E\leftarrow\mathcal F} A
=\begin{pmatrix}2&0\\0&1\end{pmatrix}
 \begin{pmatrix}1&1\\1&2\end{pmatrix}
=\begin{pmatrix}2&2\\1&2\end{pmatrix}.
$$
直接算 $BA$ 虽然尺寸相配，却把 $T$ 的输出当成了标准坐标，所得第二行为 $(0,1)$，不是正确的 $(1,2)$。

设输出标准坐标为 $(u,v)^{\mathsf T}$，则 $u=2x+2y$、$v=x+2y$。对每个 $(u,v)$ 都有唯一解 $x=u-v$、$y=v-u/2$，故合成可逆，且
$$
[(S\circ T)^{-1}]_{\mathcal E\leftarrow\mathcal E}
=\begin{pmatrix}1&-1\\-\tfrac12&1\end{pmatrix}.
$$

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解**

记二维、三维标准基分别为 $\mathcal E_2,\mathcal E_3$。由于 $(x,y)=y(1,1)+(x-y)(1,0)$ 是唯一展开，$\mathcal B$ 是一组基，且
$$
P_{\mathcal E_2\leftarrow\mathcal B}=\begin{pmatrix}1&1\\1&0\end{pmatrix}.
$$
对输出端，设 $(r,s,t)=\alpha(1,0,0)+\beta(1,1,0)+\gamma(0,1,1)$，则 $(r,s,t)=(\alpha+\beta,\beta+\gamma,\gamma)$。唯一解为 $\gamma=t$、$\beta=s-t$、$\alpha=r-s+t$，这既验证了 $\mathcal C$ 是一组基，也给出
$$
P_{\mathcal C\leftarrow\mathcal E_3}
=\begin{pmatrix}1&-1&1\\0&1&-1\\0&0&1\end{pmatrix}.
$$
$T$ 的两个标准基向量的像分别是 $(1,1,0)$ 和 $(1,-1,1)$，所以
$$
[T]_{\mathcal C\leftarrow\mathcal B}
=\begin{pmatrix}1&-1&1\\0&1&-1\\0&0&1\end{pmatrix}
\begin{pmatrix}1&1\\1&-1\\0&1\end{pmatrix}
\begin{pmatrix}1&1\\1&0\end{pmatrix}
=\begin{pmatrix}3&0\\-1&1\\1&0\end{pmatrix}.
$$
对于 $v=(2,1)$，输入坐标是 $(1,1)^{\mathsf T}$，乘得输出坐标 $(3,0,1)^{\mathsf T}$。还原为 $3(1,0,0)+(0,1,1)=(3,1,1)$，与直接代入 $T(2,1)$ 的结果相同。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解**

若 $S\circ T=\operatorname{id}_V$，则 $T(u)=T(v)$ 时，对两边施加 $S$ 得 $u=v$，所以 $T$ 单射。

反过来，设 $T$ 单射，取 $V$ 的一组基 $(v_1,\ldots,v_n)$。若 $\sum_j a_jT(v_j)=0$，则 $T(\sum_j a_jv_j)=T(0)$，故 $\sum_j a_jv_j=0$，各 $a_j$ 都为零。因此 $(T(v_1),\ldots,T(v_n))$ 是 $W$ 中的线性无关组。因为 $W$ 有限维，将它扩充为 $W$ 的一组基。指定 $S(T(v_j))=v_j$，并令 $S$ 将所有补入的基向量送到 $0\in V$。指定基向量的像给出唯一的线性映射 $S:W\to V$。$S\circ T$ 在 $V$ 的每个基向量上都与恒等映射相同，所以 $S\circ T=\operatorname{id}_V$。这也适用于 $V$ 的基为空的情形。

在已有这个等式时，再有 $T\circ S=\operatorname{id}_W$ 的充要条件是 $T$ 满射。必要性来自 $w=T(S(w))$。若 $T$ 满射，对每个 $w\in W$ 取 $v$ 使 $w=T(v)$，则
$$
T(S(w))=T(S(T(v)))=T(v)=w,
$$
所以另一侧的等式也成立。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解**

令 $u=(1,0)$、$v=(-1,1)$。任意 $(x,y)$ 可唯一写成 $(x+y)u+yv$，故 $(u,v)$ 是一组基。由于 $T(u)=u$、$T(v)=0$，两端都用 $(u,v)$ 时，矩阵就是 $\begin{pmatrix}1&0\\0&0\end{pmatrix}$。

对任意 $(x,y)$，$T(T(x,y))=T(x+y,0)=(x+y,0)=T(x,y)$。若有某组基使两端都用它时矩阵为 $N$，则由合成矩阵公式必须有 $N^2=N$。但 $N^2=0$ 而 $N\ne0$，所以不存在这样的基。

若允许两端分别选基，则可以。取输入基 $(v,u)$、输出基 $(u,v)$。第一个输入基向量 $v$ 的像为零，第二个输入基向量 $u$ 的像为第一个输出基向量，两列依次为 $(0,0)^{\mathsf T}$、$(1,0)^{\mathsf T}$，恰好得到 $N$。此时不能用 $N^2$ 表示 $T\circ T$，因为第一次的输出基不是第二次的输入基。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解**

由定义 4.1 后的公式，有向面积为 $1\cdot3-2t=3-2t$。普通面积等于 $5$，即 $|3-2t|=5$。当 $3-2t=5$ 时，$t=-1$，有向面积为 $5$；当 $3-2t=-5$ 时，$t=4$，有向面积为 $-5$。

由定理 4.5 的二阶公式及定理 4.10，矩阵奇异当且仅当 $3-2t=0$，即 $t=\frac32$。此时 $2v=3u$，所以可取
$$
x=\begin{pmatrix}-3\\2\end{pmatrix},\qquad [u\ v]x=-3u+2v=0.
$$

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解**

先交换第一、二行。新的第一、二行分别是 $(1,1,0)$、$(0,1,2)$。第三行减去新第一行的两倍，变成 $(0,1,t)$；再减去新第二行，得到上三角矩阵
$$
U=\begin{pmatrix}1&1&0\\0&1&2\\0&0&t-2\end{pmatrix}.
$$
按命题 4.6，只有首次换行改变了符号，两次行倍加都不改变行列式。由命题 4.7，
$$
\det B_t=-\det U=-(t-2)=2-t.
$$
这些步骤没有除以任何含 $t$ 的量，故结果也覆盖 $t=2$。由定理 4.10，$B_t$ 当且仅当 $t\ne2$ 时可逆。$t=5$ 时 $\det B_5=-3$，由命题 4.12，有向体积为 $-3$，普通体积为 $3$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解**

取
$$
A=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
B=\begin{pmatrix}0&0\\0&1\end{pmatrix}.
$$
二者均非零，由命题 4.7 得 $\det A=\det B=0$，再由定理 4.10 知二者均奇异。但 $A+B=I_2$，故 $\det(A+B)=1$。

一般地，$A+B$ 的两行分别是 $a_1+b_1$ 和 $a_2+b_2$。按定义 4.3，先对第一行展开，再在所得的每一项中对第二行展开，得到
$$
\det(A+B)
=\det\begin{pmatrix}a_1\\a_2\end{pmatrix}
+\det\begin{pmatrix}a_1\\b_2\end{pmatrix}
+\det\begin{pmatrix}b_1\\a_2\end{pmatrix}
+\det\begin{pmatrix}b_1\\b_2\end{pmatrix}.
$$
首末两项是 $\det A$ 和 $\det B$，中间两项并不一定相消。上面的反例中，第一项混合行列式为 $1$，第二项混合行列式为 $0$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解**

由定理 4.8 和定义 4.3，$\det P\,\det(P^{-1})=\det I_n=1$，故
$$
\det(P^{-1})=\frac1{\det P}.
$$

任取 $V$ 的两组有序基 $\mathcal B,\mathcal C$，并分别记 $T$ 在这两组基下的矩阵为 $A_{\mathcal B},A_{\mathcal C}$。按前文“矩阵与换基”的坐标关系，令 $P$ 的列为 $\mathcal C$ 的基向量在 $\mathcal B$ 下的坐标，则对每个 $x\in V$，有 $[x]_{\mathcal B}=P[x]_{\mathcal C}$。两组都是同一空间的基，坐标转换可反向进行，所以 $P$ 可逆。将坐标关系用于 $Tx$，得到
$$
A_{\mathcal B}P[x]_{\mathcal C}=[Tx]_{\mathcal B}
=P A_{\mathcal C}[x]_{\mathcal C}.
$$
由于 $[x]_{\mathcal C}$ 遍历 $\mathbb R^n$，特别可以依次取每个标准列向量，所以 $A_{\mathcal B}P$ 和 $P A_{\mathcal C}$ 的对应列相等。于是 $A_{\mathcal C}=P^{-1}A_{\mathcal B}P$。两次应用定理 4.8，
$$
\det A_{\mathcal C}
=\frac1{\det P}\,\det A_{\mathcal B}\,\det P
=\det A_{\mathcal B}.
$$
只有 $\det P$ 用作除数，因而此结论不要求 $T$ 可逆。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解**

若 $(i,j)$ 是排列 $\sigma$ 的一个逆序对，则 $i<j$ 且 $\sigma(j)<\sigma(i)$。在 $\sigma^{-1}$ 中，位置 $\sigma(j)$ 排在 $\sigma(i)$ 前面，而这两个位置上的值依次为 $j,i$，仍是逆序。因此 $(i,j)\mapsto(\sigma(j),\sigma(i))$ 把 $\sigma$ 的逆序对送到 $\sigma^{-1}$ 的逆序对。反向用同一规则即可还原，故 $\operatorname{inv}(\sigma)=\operatorname{inv}(\sigma^{-1})$。

对 $A^{\mathsf T}$ 应用定理 4.5，并在乘积中改用下标 $j=\sigma(i)$，得到
$$
\begin{aligned}
\det(A^{\mathsf T})
&=\sum_{\sigma\in S_n}(-1)^{\operatorname{inv}(\sigma)}
  \prod_{i=1}^n a_{\sigma(i),i}\\
&=\sum_{\sigma\in S_n}(-1)^{\operatorname{inv}(\sigma^{-1})}
  \prod_{j=1}^n a_{j,\sigma^{-1}(j)}
=\det A.
\end{aligned}
$$
最后一步使用了取逆是 $S_n$ 到自身的双射。

若 $A'$ 是把 $A$ 的第 $j$ 列的 $c$ 倍加到第 $i$ 列所得的矩阵，其中 $i\ne j$、$c\in\mathbb R$，则 $(A')^{\mathsf T}$ 是把 $A^{\mathsf T}$ 的第 $j$ 行的 $c$ 倍加到第 $i$ 行所得的矩阵。由命题 4.6，两个转置矩阵的行列式相等，再用刚证得的转置等式，便有 $\det A'=\det A$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 对任意 $a$，交换 $x,y$ 不改变 $B_a(x,y)$。固定 $y$ 时，$B_a(x,y)=x_1(y_1+a y_2)+x_2(a y_1+2y_2)$ 是 $x$ 的线性函数。按定义 5.1，只需进一步检查正定性。配方得
$$
B_a(x,x)=x_1^2+2ax_1x_2+2x_2^2
=(x_1+a x_2)^2+(2-a^2)x_2^2.
$$
若 $|a|<\sqrt{2}$，两项都非负，且只有 $x_2=0$、$x_1=0$ 时才同时为零。若 $|a|\ge\sqrt{2}$，取非零向量 $x=(-a,1)$，则 $B_a(x,x)=2-a^2\le0$。所以参数范围是 $(-\sqrt{2},\sqrt{2})$，两个端点对应的非零零平方长度向量分别是 $(-\sqrt{2},1)$ 和 $(\sqrt{2},1)$。

当 $a=1$ 时，$B_1((s,t),(1,0))=s+t$。因 $(1,0)$ 张成所给子空间，由线性性和定义 5.10，只需令 $s+t=0$。正交补为 $\operatorname{span}\{(1,-1)\}$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 若 $x,y$ 中有一个是零向量，两个不等式都取等。先设二者都非零。按命题 5.5 证明中的平方展开，三角不等式取等当且仅当 $\langle x,y\rangle=\|x\|\|y\|$。由定理 5.4，此时 $x,y$ 线性相关，故可写 $x=\lambda y$。等式两边分别为 $\lambda\|y\|^2$ 和 $|\lambda|\|y\|^2$，所以 $\lambda>0$。反过来，任意 $\lambda>0$ 都使这两个值相等。因此两个非零向量恰在一个是另一个的正倍数时取等。

对 $x=(x-y)+y$ 与 $y=(y-x)+x$ 分别用三角不等式，并由命题 5.5 得 $\|y-x\|=\|x-y\|$，可得
$$
\|x\|-\|y\|\le\|x-y\|,\qquad
\|y\|-\|x\|\le\|x-y\|.
$$
合起来就是所求不等式。判断等号时，交换 $x,y$ 不改变问题，故可设 $\|x\|\ge\|y\|$。若两个向量非零且 $x=y$，两边都是零。否则，在二者非零且 $x\ne y$ 时，取等恰好意味着 $\|x\|=\|x-y\|+\|y\|$。由刚证明的三角等号条件，$x-y=\mu y$，其中 $\mu>0$，所以 $x=(1+\mu)y$。反过来，若 $x=\lambda y$ 且 $\lambda>0$，数乘公式给出两边都等于 $|\lambda-1|\|y\|$。所以这个不等式的取等条件与三角不等式相同。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** $v_1$ 非零，且 $v_2$ 不是 $v_1$ 的倍数，满足定理 5.8 的线性无关条件。计算得
$$
q_1=\frac{(1,1,1)}{\sqrt{3}},\qquad
r_2=v_2-\frac13(1,1,1)=\frac13(2,-1,-1),\qquad
q_2=\frac{(2,-1,-1)}{\sqrt{6}}.
$$
其中减去的项来自 $\langle v_2,q_1\rangle=1/\sqrt{3}$。由定理 5.8，$q_1,q_2$ 是 $W$ 的标准正交基。由定理 5.11，
$$
p=\langle x,q_1\rangle q_1+\langle x,q_2\rangle q_2
=\frac13(1,1,1)-\frac16(2,-1,-1)
=\left(0,\frac12,\frac12\right).
$$
因此 $x=p+r$，其中 $r=x-p=(0,1/2,-1/2)$。$r$ 与 $v_1,v_2$ 的内积都为零，故与它们的张成空间正交。

第三个输入满足 $v_3=v_1-v_2\in W$。按定义 5.6 后的取系数公式，$\sum_{i=1}^2\langle v_3,q_i\rangle q_i$ 已经等于 $v_3$。减去它，余项就是零，不能归一化。这里不是原来的平面缺少一根基向量，而是第三个输入没有带来新的方向。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 每个取值 $f\mapsto f(j)$ 都保持加法和数乘，所以给定公式对第一变量线性；实数乘法可交换，所以公式对称。$\langle f,f\rangle$ 是三个实数的平方和，非负。若平方和为零，三个取值都为零。写 $f(t)=a+bt+ct^2$，由 $f(0)=0$ 得 $a=0$，再由 $f(1)=f(2)=0$ 得
$$
b+c=0,\qquad 2b+4c=0.
$$
第二式减去第一式的两倍得到 $2c=0$，从而 $c=b=0$。所以 $f$ 是零多项式。定义 5.1 的三条公理均满足。

子空间 $\operatorname{span}\{1,t\}$ 可改用基 $1,t-1$。这两个多项式的内积为 $-1+0+1=0$，平方长度分别为 $3$ 和 $2$。各自归一化后使用定理 5.11，得到投影
$$
\frac{\langle t^2,1\rangle}{3}\cdot 1+
\frac{\langle t^2,t-1\rangle}{2}(t-1)
=\frac53+2(t-1)=2t-\frac13.
$$
这里 $\langle t^2,1\rangle=0+1+4=5$，而 $\langle t^2,t-1\rangle=0+0+4=4$。

在次数不超过 $3$ 的空间上，非零多项式 $t(t-1)(t-2)$ 在三个取值点都为零，所以用这个公式算出的平方长度是零。正定性失败，同一公式不再是内积。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 令 $p=P_Wx$，$s=P_Up$。由定理 5.11，$x-p\in W^\perp$、$p-s\in U^\perp$。由于 $U\subseteq W$，任何与 $W$ 中所有向量正交的向量也与 $U$ 中所有向量正交，故 $W^\perp\subseteq U^\perp$。又因 $U^\perp$ 是线性子空间，
$$
x-s=(x-p)+(p-s)\in U^\perp.
$$
而 $s\in U$，由定理 5.11 的唯一性得 $s=P_Ux$，即第一个等式。

再看上面的和：$x-p\in W^\perp$，而 $p-s\in W$，因为 $p\in W$ 且 $s\in U\subseteq W$。应用命题 5.5 的勾股恒等式，得到
$$
\|x-s\|^2=\|x-p\|^2+\|p-s\|^2.
$$
代回 $p=P_Wx$、$s=P_Ux$，就是第二个等式。由定理 5.11，两种最短距离相等恰在 $\|p-s\|^2=0$ 时，即 $p=s$ 时。这又等价于 $P_Wx\in U$：若 $p=s$，则 $p\in U$；若 $p\in U$，它相对于 $U$ 的正交分解就是 $p=p+0$，所以 $P_Up=p$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 取行列式得
$$
\chi_B(t)=\det\begin{pmatrix}t+2&-2\\1&t-1\end{pmatrix}
=(t+2)(t-1)+2=t(t+1).
$$
由命题 6.5，实特征值恰为 $0,-1$。对 $\lambda=0$，$B(x,y)^{\mathsf T}=0$ 等价于 $x=y$，所以 $E_0(B)=\mathbb R(1,1)^{\mathsf T}$。对 $\lambda=-1$，$(B+I_2)(x,y)^{\mathsf T}=0$ 等价于 $x=2y$，所以 $E_{-1}(B)=\mathbb R(2,1)^{\mathsf T}$。

取 $S=\begin{pmatrix}1&2\\1&1\end{pmatrix}$，其行列式为 $-1$，故可逆。$B$ 把 $S$ 的第一列送到零，把第二列送到其相反向量，因此 $BS=S\operatorname{diag}(0,-1)$，也就是 $S^{-1}BS=\operatorname{diag}(0,-1)$。按命题 6.3，每条一维不变子空间都由某个特征向量生成。两个特征空间恰好各是一条直线，所以它们就是全部一维实不变子空间。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 由于 $tI_3-A_s$ 是上三角矩阵，$\chi_{A_s}(t)=(t-1)^2(t-s)$。

先设 $s\ne1$。对特征值 $1$，方程 $(A_s-I_3)(x,y,z)^{\mathsf T}=0$ 给出
$$
sy+z=0,\qquad (s-1)z=0.
$$
于是 $z=0$，并且 $sy=0$。若 $s=0$，则 $x,y$ 自由，$E_1(A_s)$ 维数为 $2$；若 $s\ne0$，则 $y=0$，$E_1(A_s)$ 维数为 $1$。对特征值 $s$，方程给出 $(1-s)y=0$ 和 $(1-s)x+sy+z=0$，所以 $y=0$、$z=(s-1)x$。因此 $E_s(A_s)=\mathbb R(1,0,s-1)^{\mathsf T}$，维数为 $1$。由定理 6.10，在 $s\ne1$ 的范围内，恰好 $s=0$ 时可对角化，此时可取基
$$
(1,0,0)^{\mathsf T},\qquad (0,1,0)^{\mathsf T},\qquad (1,0,-1)^{\mathsf T}.
$$

再设 $s=1$。此时唯一的特征值是 $1$，方程 $(A_1-I_3)(x,y,z)^{\mathsf T}=0$ 等价于 $y+z=0$。这个平面只有二维，按定理 6.10 不可对角化。综上，所求参数只有 $s=0$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 沿 $tI_3-A$ 的第三列展开，其中 $A$ 是 $T$ 的标准基矩阵，得到
$$
\chi_T(t)=\det\begin{pmatrix}t&1&0\\-1&t&0\\0&0&t-2\end{pmatrix}
=(t^2+1)(t-2).
$$
复化后的矩阵不变（定义 6.6），所以特征多项式相同。由命题 6.5，在实数上唯一的特征值是 $2$，在复数上则有 $2,i,-i$。当 $\lambda=2$ 时，前两个坐标满足 $-y=2x$、$x=2y$，联立得到 $x=y=0$；第三个坐标任意。因此 $E_2(T)=\mathbb R(0,0,1)^{\mathsf T}$，而 $E_2(T_{\mathbb C})=\mathbb C(0,0,1)^{\mathsf T}$。当 $\lambda=i$ 或 $\lambda=-i$ 时，$(2-\lambda)z=0$ 强制 $z=0$，前两个坐标满足 $y=-\lambda x$，且 $\lambda^2=-1$ 保证第二个方程成立。因此
$$
E_\lambda(T_{\mathbb C})=\mathbb C(1,-\lambda,0)^{\mathsf T},
\qquad \lambda\in\{i,-i\}.
$$

实特征空间的维数之和只有 $1$，而复化后有三个不同的特征值。由定理 6.10，$T$ 在实数上不可对角化，$T_{\mathbb C}$ 在复数上可对角化。平面 $W=\{(x,y,0):x,y\in\mathbb R\}$ 对 $T$ 不变，因为 $T(x,y,0)=(-y,x,0)$。它与唯一的实特征空间只交于零，所以其中没有实特征向量。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 对任意 $v\in V$，写成
$$
v=(v-T(v))+T(v).
$$
由 $T^2=T$，有 $T(v-T(v))=T(v)-T^2(v)=0$，以及 $T(T(v))=T(v)$。所以第一项属于 $E_0(T)$，第二项属于 $E_1(T)$。若另有一个这样的分解，相减可知两个第一分量的差既被 $T$ 送到零，又被 $T$ 固定，只能是零。于是第二分量也相同。

分别取两个空间的基，合并后由分解的存在性知它们张成 $V$，由分解的唯一性及组内的线性无关性知它们线性无关。基中的非零向量都是特征向量，故由定理 6.10，$T$ 可对角化。如果某个分量空间是 $\{0\}$，只需为它取空基。

又因为 $T^2=T$，每个像向量都被 $T$ 固定；反过来，若 $T(u)=u$，则 $u$ 就是 $T$ 的像向量。因此 $E_1(T)=T(V)$，维数为 $r$，而由上述基的计数，$\dim E_0(T)=n-r$。在这组基下，矩阵的对角线上有 $n-r$ 个 $0$ 和 $r$ 个 $1$。由定义 6.4 和命题 6.5，
$$
\chi_T(t)=t^{n-r}(t-1)^r.
$$

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 记不同的实特征值为 $\lambda_1,\ldots,\lambda_r$。若 $r=0$，由定理 6.10 和可对角化假设，$V=\{0\}$，于是 $W=\{0\}$，结论成立。以下设 $r\ge1$。因为 $T$ 有特征向量基，所以各特征空间之和是 $V$；由命题 6.8，每个 $w\in W$ 都有唯一的表示
$$
w=w_1+\cdots+w_r,\qquad w_j\in E_{\lambda_j}(T).
$$
还需要证明各个 $w_j$ 自己就在 $W$ 中。

固定 $j$，把 $T-\lambda_k I_V$（$k\ne j$）按下标顺序依次作用在 $w$ 上。每一步都把 $W$ 中的向量送回 $W$，因为 $w'\in W$ 时，$T(w')$ 和 $\lambda_k w'$ 都在 $W$。在分量 $w_i$ 上，每一步只乘上 $\lambda_i-\lambda_k$。当 $i\ne j$ 时，其中一步乘上零；对 $i=j$，最后留下
$$
\left(\prod_{k\ne j}(\lambda_j-\lambda_k)\right)w_j\in W.
$$
括号中的数非零，因为特征值互不相同；若只有一个特征值，它就是空积 $1$。除以这个数便得到 $w_j\in W$。所以分解确实由各交空间 $W\cap E_{\lambda_j}(T)$ 中的分量组成，其唯一性仍由命题 6.8 保证。

现在分别取这些交空间的基。合并后的向量组张成 $W$，而分量的唯一性与组内基向量的线性无关性保证合并后仍线性无关。每个基向量都是限制映射 $T|_W$ 的特征向量，因为它在 $W$ 内仍被乘以原来的特征值。由定理 6.10，$T|_W$ 可对角化。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 沿用例 7.8 的判据：$\lambda$ 是特征值当且仅当 $\det(A-\lambda I_2)=0$。这里
$$
\det(A-\lambda I_2)=(3-\lambda)(11-\lambda)-9=(\lambda-2)(\lambda-12).
$$
对 $\lambda=2$，方程 $(A-2I_2)x=0$ 化为 $x_1=3x_2$；对 $\lambda=12$，方程 $(A-12I_2)x=0$ 化为 $x_2=-3x_1$。分别取 $(3,1)^\top$、$(-1,3)^\top$。它们内积为零，长度均为 $\sqrt{10}$。记归一化后的向量为 $p_1,p_2$，则可取
$$
Q=[p_1,p_2]=\frac1{\sqrt{10}}\begin{pmatrix}3&-1\\1&3\end{pmatrix},
\qquad D=\operatorname{diag}(2,12).
$$
因为 $AQ=QD$ 且 $Q^\top Q=I_2$，所以 $Q^\top A Q=D$。由命题 7.7，在 $z=Q^\top x$ 中，$q_A(x)=2z_1^2+12z_2^2$。

在给定曲线上，命题 7.7 给出 $2\|x\|^2\le24\le12\|x\|^2$，所以 $\sqrt2\le\|x\|\le 2\sqrt3$。要达到距离下界，必须在不等式 $24\le12\|x\|^2$ 中取等，即 $x$ 在特征值 $12$ 的特征空间中。曲线上满足这一条件的点恰为 $\pm\sqrt2\,p_2$。要达到距离上界，则须有 $24=2\|x\|^2$，这恰在曲线上的两点 $\pm2\sqrt3\,p_1$ 处成立。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 因为 $a^\top a=3$，每个 $x\in\mathbb R^3$ 都能唯一写成 $x=\alpha a+w$，其中 $\alpha=a^\top x/3$、$a^\top w=0$。代入可得
$$
A_t x=(1+3t)\alpha a+w.
$$
若 $t\ne0$，直线 $\mathbb R a$ 上的特征值为 $1+3t$，平面 $a^\perp$ 上的特征值为 $1$。这两个值不同。若 $A_t x=\lambda x$，比较分解的两部分可得 $(1+3t-\lambda)\alpha a=0$、$(1-\lambda)w=0$。非零的 $x$ 至少有一个非零分量，因而没有其他特征值，相应的特征空间正是上述直线和平面。若 $t=0$，$A_t=I_3$，唯一的特征值是 $1$，其特征空间为 $\mathbb R^3$。

$A_t$ 实对称，由定理 7.5 和命题 7.7，最大值是最大的特征值，最大点是对应特征空间中的全部单位向量。因此：

- $t>0$ 时，最大值为 $1+3t$，最大点为 $\pm a/\sqrt3$。
- $t<0$ 时，最大值为 $1$，最大点为满足 $a^\top x=0$ 的所有单位向量。
- $t=0$ 时，最大值为 $1$，每个单位向量都是最大点。

方阵不可逆当且仅当它有非零核，也就是 $0$ 是特征值。因此恰在 $t=-1/3$ 时不可逆，此时核为 $\mathbb R a$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 记 $\lambda=q_A(u)$。对任意 $h\in\mathbb R^n$，当 $t$ 充分接近 $0$ 时，单位向量 $(u+th)/\|u+th\|$ 靠近 $u$。由局部极大条件，$R_A(u+th)$ 在 $t=0$ 处取局部最大值。按命题 7.2 证明中的变分公式 $(7.2)$，它对 $t$ 的导数在 $0$ 处等于 $2\langle h,Au-\lambda u\rangle$，故这个内积为零。取 $h=Au-\lambda u$，得到 $Au=\lambda u$。

设 $\lambda_+$ 为 $A$ 的最大特征值。若 $\lambda<\lambda_+$，由定理 7.5 可取属于 $\lambda_+$ 的单位特征向量 $v$，且由命题 7.6，$v\perp u$。用 $Au=\lambda u$、$Av=\lambda_+v$ 展开可得
$$
R_A(u+tv)=\frac{\lambda+t^2\lambda_+}{1+t^2}>\lambda\qquad(t\ne0).
$$
把 $u+tv$ 归一化，所得单位向量在 $t\to0$ 时趋于 $u$，而它的二次型值严格大于 $q_A(u)$。这与局部极大矛盾。因此 $\lambda=\lambda_+$，由命题 7.7，$u$ 是全局最大点。

作为反例，取 $A=\operatorname{diag}(2,0,-1)$，$u=(0,1,0)^\top$。它是特征值 $0$ 的单位特征向量。分别以 $e_1=(1,0,0)^\top$、$e_3=(0,0,1)^\top$ 扰动它，有
$$
R_A(u+te_1)=\frac{2t^2}{1+t^2}>0,\qquad
R_A(u+te_3)=-\frac{t^2}{1+t^2}<0\qquad(t\ne0).
$$
两个扰动归一化后都趋于 $u$，所以任意靠近 $u$ 的球面邻域内都有二次型值大于 $0$ 的点，也有小于 $0$ 的点。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 设 $K=(B-B^\top)/2$，则 $B=S+K$，且 $K^\top=-K$。对任意实向量 $x$，标量 $x^\top Kx$ 等于其转置，故
$$
x^\top Kx=x^\top K^\top x=-x^\top Kx.
$$
因此 $x^\top Kx=0$，而 $x^\top Bx=x^\top Sx$。对非零 $x$ 除以 $x^\top x$，即得 $R_B(x)=R_S(x)$。由于 $S^\top=S$，由定理 7.5 和命题 7.7，$R_B$ 在单位球面上的最大值就是 $S$ 的最大特征值。

取反例 7.9 中的 $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$，令 $B=2I_2+J$。此时 $S=2I_2$，因而 $R_B(x)=2$ 对每个非零 $x$ 成立。若 $Bx=\lambda x$ 对某个非零实向量和实数 $\lambda$ 成立，则 $Jx=(\lambda-2)x$，与反例 7.9 中 $J$ 没有实特征值的结论矛盾。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 先设 $P$ 实对称。由定理 7.5，$P$ 有一组标准正交特征基。若其中一列 $q$ 满足 $Pq=\lambda q$，则 $P^2=P$ 给出 $\lambda^2q=\lambda q$，所以 $\lambda\in\{0,1\}$。在这组基下，$P$ 保留对应特征值 $1$ 的坐标，将对应 $0$ 的坐标清零。因此像由特征值 $1$ 对应的基向量张成，核由特征值 $0$ 对应的基向量张成。两组向量来自同一组标准正交基，故像与核正交。

反过来，设像与核正交。对任意 $x$，有
$$
x=Px+(x-Px),\qquad Px\in\operatorname{im}P,\qquad P(x-Px)=0.
$$
对 $y$ 作同样分解，利用像与核正交，得到
$$
\langle Px,y\rangle=\langle Px,Py\rangle=\langle x,Py\rangle.
$$
因此 $x^\top(P^\top-P)y=0$ 对所有 $x,y\in\mathbb R^n$ 成立。让 $x,y$ 分别取各个标准坐标向量，就得到 $P^\top-P$ 的每个条目都是零，故 $P$ 实对称。

最后，任取 $y\in\operatorname{im}P$，则 $Px-y$ 属于像，$x-Px$ 属于核。展开平方并用两者的内积为零，得到
$$
\|x-y\|^2=\|x-Px\|^2+\|Px-y\|^2.
$$
右端第一项与 $y$ 无关，第二项恰在 $y=Px$ 时为零。由于 $Px$ 本身属于像，它就是唯一的最近点。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 计算得 $C^TC=\begin{pmatrix}2&1\\1&2\end{pmatrix}$。取 $v_1=(1,1)^T/\sqrt2$、$v_2=(1,-1)^T/\sqrt2$，乘以 $C^TC$ 分别得到 $3v_1$ 和 $v_2$。这两个向量构成标准正交基，故按定义 8.2，奇异值为 $\sqrt3,1$。

相乘得 $Cv_1=(1,2,1)^T/\sqrt2$、$Cv_2=(1,0,-1)^T/\sqrt2$。按定理 8.3 构造
$$
u_1=\frac{(1,2,1)^T}{\sqrt6},\qquad
u_2=\frac{(1,0,-1)^T}{\sqrt2},\qquad
u_3=\frac{(1,-1,1)^T}{\sqrt3}.
$$
前两个向量是归一化后的像。补入的 $u_3$ 长度为 $1$，且 $1-2+1=0$、$1-1=0$，所以它与前两个向量都正交。令
$$
U=[u_1\ u_2\ u_3],\qquad V=[v_1\ v_2],\qquad
\Sigma=\begin{pmatrix}\sqrt3&0\\0&1\\0&0\end{pmatrix}.
$$
上面的两次乘法给出 $CV=U\Sigma$，故 $C=U\Sigma V^T$。由命题 8.7，$\|C\|_{2\to2}=\sqrt3$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 若 $a=0$ 或 $b=0$，则 $A=0$，$\min(m,n)$ 个奇异值全为零，$\operatorname{im}A=\{0\}$，$\ker A=\mathbb R^n$。

若 $a,b$ 都非零，则
$$
Ax=a(b^Tx),\qquad A^TA=\|a\|_2^2bb^T.
$$
像包含在 $\operatorname{span}\{a\}$ 中，又因 $Ab=\|b\|_2^2a$，像恰是这条直线。$Ax=0$ 当且仅当 $b^Tx=0$，所以核是 $b^\perp$。$A^TA$ 在 $b$ 的方向上乘以 $\|a\|_2^2\|b\|_2^2$，在 $b^\perp$ 上为零。由定义 8.2，唯一的正奇异值是 $\sigma_1=\|a\|_2\|b\|_2$，奇异值表的其余 $\min(m,n)-1$ 项全为零。

取 $v_1=b/\|b\|_2$、$u_1=a/\|a\|_2$，则 $Av_1=\sigma_1u_1$。分别取 $b^\perp$ 和 $a^\perp$ 的标准正交基来补齐右、左基；补入的每个右向量都被 $A$ 送到零。因此取 $\Sigma$ 的第一对角元为 $\sigma_1$、其余元素为零，即得到完整分解。若某一侧的正交补是零空间，该侧不用再补向量。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 若 $A\ne0$，令 $r$ 为正奇异值的个数。对单位向量 $x=\sum_{i=1}^n c_iv_i$，用命题 8.7 的展开式与 $\sum_{i=1}^n c_i^2=1$，得到
$$
\sigma_1^2-\|Ax\|_2^2
=\sum_{i=1}^r(\sigma_1^2-\sigma_i^2)c_i^2
+\sigma_1^2\sum_{i=r+1}^n c_i^2.
$$
各项非负。对 $i\le t$，对应系数为零；对 $i>t$，对应系数严格为正。因此等号成立当且仅当 $c_i=0$ 对每个 $i>t$ 都成立。所求的正是 $\operatorname{span}\{v_1,\ldots,v_t\}$ 内的所有单位向量。

例题 8.5 中 $t=2$，这个空间由 $(1,1,0)^T$ 和 $(0,0,1)^T$ 张成，故所求向量为所有满足 $2a^2+b^2=1$ 的 $(a,a,b)^T$。若 $A=0$，则 $\|A\|_{2\to2}=0$，每个单位向量都达到上界。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 有
$$
M_s^TM_s=\frac12\begin{pmatrix}1+s^2&1-s^2\\1-s^2&1+s^2\end{pmatrix}.
$$
在标准正交向量 $v_1=(1,1)^T/\sqrt2$、$v_2=(1,-1)^T/\sqrt2$ 上，这个矩阵的特征值分别为 $1,s^2$。由定义 8.2 及 $0<s<1$，奇异值依次为 $1,s$。所以由命题 8.7，精确秩为 $2$；按定义 8.9，阈值依次为 $s/2$、$s$、$1$ 时，数值秩依次为 $2,1,0$。

由于 $M_sv_1=(1,0)^T$，按阈值 $s$ 只保留第一项，得到
$$
(M_s)_1=\frac1{\sqrt2}\begin{pmatrix}1&1\\0&0\end{pmatrix}.
$$
由命题 8.10，误差的算子范数为 $s$。取单位输入 $v_2$，有 $(M_s)_1v_2=0$、$M_sv_2=(0,s)^T$，所以在这个输入上误差的长度恰为 $s$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 取 $A$ 的一组奇异值分解。由于 $B$ 的像至多是 $k$ 维的，$Bv_1,\ldots,Bv_{k+1}$ 线性相关。取一组不全为零的系数，使这些像的线性组合为零。用同一组系数组合 $v_1,\ldots,v_{k+1}$，所得向量非零，因为这些右向量线性无关。将其归一化，得到单位向量 $x=\sum_{i=1}^{k+1}c_i v_i$，满足 $Bx=0$。

由定理 8.3，$Av_i=\sigma_i u_i$ 对 $1\le i\le k+1\le p$ 成立，包括 $\sigma_i=0$ 的项。利用左、右向量的标准正交性，得到
$$
\|(A-B)x\|_2^2=\|Ax\|_2^2
=\sum_{i=1}^{k+1}\sigma_i^2c_i^2
\ge \sigma_{k+1}^2\sum_{i=1}^{k+1}c_i^2
=\sigma_{k+1}^2.
$$
定义 8.6 中的上确界至少等于这个单位输入上的误差长度，所以下界成立。

令 $q=r_\tau(A)$。命题 8.10 给出的截断 $A_q$ 的秩为 $q$，误差不超过 $\tau$：若 $q<p$，下一项满足 $\sigma_{q+1}\le\tau$；若 $q=p$，没有舍去任何项。反过来，若某个 $B$ 的秩为 $k<q$，则 $k<p$，且 $\sigma_{k+1}>\tau$。刚证明的下界给出 $\|A-B\|_{2\to2}>\tau$，与要求矛盾。若 $q=0$，本来就没有更低的秩。因此最小可能的秩正是 $q$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 由命题 9.3，最小二乘解恰为下列法方程的解：
$$
\begin{pmatrix}2&1\\1&2\end{pmatrix}
\begin{pmatrix}x_1\\x_2\end{pmatrix}
=\begin{pmatrix}3\\2\end{pmatrix}.
$$
第一式乘以 $2$ 再减第二式，得 $3x_1=4$；代回得 $x_2=1/3$。这是唯一解。拟合向量与残差分别为
$$
Ax=\begin{pmatrix}4/3\\5/3\\1/3\end{pmatrix},
\qquad
b-Ax=\frac13\begin{pmatrix}-1\\1\\-1\end{pmatrix}.
$$
残差与第一列的内积是 $(-1+1)/3=0$，与第二列的内积是 $(1-1)/3=0$。最小残差范数为 $\sqrt3/3$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 把 $A$ 写成列向量 $(1,0)^\mathsf{T}$ 与行向量 $(1,-1,2)$ 的乘积。两者的长度分别为 $1$ 和 $\sqrt6$，因此令
$$
u_1=\begin{pmatrix}1\\0\end{pmatrix},
\qquad v_1=\frac1{\sqrt6}\begin{pmatrix}1\\-1\\2\end{pmatrix},
\qquad \sigma_1=\sqrt6,
$$
就有 $A=\sigma_1u_1v_1^\mathsf{T}$。两向量都是单位向量，可各自补成正交归一基；这就是只有一个非零奇异值的 SVD。由定义 9.5 和定理 9.6，
$$
A^+=\frac16\begin{pmatrix}1&0\\-1&0\\2&0\end{pmatrix},
\qquad
x_*=A^+b=\begin{pmatrix}1/2\\-1/2\\1\end{pmatrix}.
$$
定理 9.6 给出 $AA^+b=u_1u_1^\mathsf{T}b=(3,0)^\mathsf{T}$。所以残差为 $(0,-1)^\mathsf{T}$，最小残差范数为 $1$。由命题 9.2，全部解恰好满足 $Ax=(3,0)^\mathsf{T}$，即 $x_1-x_2+2x_3=3$。写成参数形式就是 $(3+s-2t,s,t)^\mathsf{T}$，其中 $s,t\in\mathbb R$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 记 $S=\operatorname{im}A$。由命题 9.2，$x=0$ 是最小二乘解当且仅当 $P_Sb=A0=0$。由前文的子空间正交分解，$P_Sb=0$ 当且仅当 $b\in S^\perp$。此时，全部最小二乘解恰是满足 $Ax=P_Sb=0$ 的向量，即 $\ker A$。

若每个 $x\in\mathbb R^n$ 都是解，则零向量也是解，故由上一段知 $\ker A=\mathbb R^n$。于是 $A$ 把每个向量都映为零，所以 $A=0$。反过来，若 $A=0$，任意 $x$ 都有 $\|Ax-b\|_2=\|b\|_2$，因而每个 $x$ 都是最小二乘解。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 若 $y\in\mathbb R^m$ 满足 $AA^\mathsf{T}y=0$，则
$$
\|A^\mathsf{T}y\|_2^2=y^\mathsf{T}AA^\mathsf{T}y=0.
$$
所以 $A^\mathsf{T}y=0$，即 $y$ 垂直于 $A$ 的每一列。满行秩条件保证这些列张成 $\mathbb R^m$，故 $y=0$。由方阵的零空间判据，$AA^\mathsf{T}$ 可逆。

对任意 $b\in\mathbb R^m$，令 $c=(AA^\mathsf{T})^{-1}b$，$x_0=A^\mathsf{T}c$。则 $Ax_0=AA^\mathsf{T}c=b$，所以最小二乘解就是精确解。由命题 9.2，它们全是 $x_0+h$，其中 $h\in\ker A$。对这样的 $h$，
$$
h^\mathsf{T}x_0=h^\mathsf{T}A^\mathsf{T}c=(Ah)^\mathsf{T}c=0.
$$
因此 $\|x_0+h\|_2^2=\|x_0\|_2^2+\|h\|_2^2$，且恰在 $h=0$ 时取到最小值。由定理 9.6，$x_0=A^+b$。这个等式对每个 $b$ 都成立，所以 $A^+=A^\mathsf{T}(AA^\mathsf{T})^{-1}$。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 若 $Gb$ 对每个 $b$ 都是最小二乘解，则由命题 9.2 和定理 9.6，$Gb$ 和 $A^+b$ 给出同一个拟合向量。因此 $(G-A^+)b\in\ker A$。令 $H=G-A^+$。由于 $I_n-A^+A$ 是投到 $\ker A$ 的正交投影，对每个 $b$ 都有 $(I_n-A^+A)Hb=Hb$，所以 $G=A^++(I_n-A^+A)H$。

反过来，若 $G$ 有所给形式，则对任意 $b$，$Gb-A^+b=(I_n-A^+A)Hb$ 属于 $\ker A$。由命题 9.2，给最小二乘解 $A^+b$ 加上这个向量，仍然是最小二乘解。

例如，取
$$
A=\begin{pmatrix}1&0\\0&0\end{pmatrix},
\qquad G=\begin{pmatrix}1&0\\1&0\end{pmatrix}.
$$
$A$ 的非零奇异值为 $1$，对应的一对左右奇异向量均为 $(1,0)^\mathsf{T}$，故 $A^+=A$。直接相乘得 $AG=AA^+$，所以每个 $Gb$ 都给出正确的拟合向量。但当 $b=(1,1)^\mathsf{T}$ 时，$Gb=(1,1)^\mathsf{T}$，而 $A^+b=(1,0)^\mathsf{T}$。两者残差相同，前者的参数范数为 $\sqrt2$，大于后者的 $1$。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** 由 10.1 节的坐标公式，交叉项系数 $4$ 对应两个非对角元 $2$。以新基向量的旧坐标为列，得到
$$
A=\begin{pmatrix}1&2\\2&1\end{pmatrix},
\qquad P=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
$$
矩阵乘法给出
$$
P^\mathsf{T}AP
=\begin{pmatrix}1&0\\1&1\end{pmatrix}
 \begin{pmatrix}1&3\\2&3\end{pmatrix}
=\begin{pmatrix}1&3\\3&6\end{pmatrix}.
$$
另一方面，若新坐标为 $(s,t)$，则旧坐标为 $(x,y)=(s+t,t)$。直接代入得
$$
q(s+t,t)=(s+t)^2+4(s+t)t+t^2=s^2+6st+6t^2.
$$
这给出同一个对称矩阵。配方得 $(s+3t)^2-3t^2$。取 $a=s+3t,\ b=\sqrt{3}\,t$，可由 $t=b/\sqrt{3},\ s=a-3t$ 反解，所以 $a^2-b^2$ 是可逆换元得到的标准形。由定理 10.5，惯性三元组为 $(1,1,0)$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** 令
$$
u=\frac{x+y}{\sqrt{2}},\qquad v=\frac{x-y}{\sqrt{2}},\qquad w=z.
$$
逆变换为 $x=(u+v)/\sqrt{2},\ y=(u-v)/\sqrt{2},\ z=w$，所以对每个 $t$ 都可用这组坐标。由 $x^2+y^2=u^2+v^2$、$2xy=u^2-v^2$ 得
$$
q_t=(t+1)u^2+(t-1)v^2+w^2.
$$
和命题 10.3 中一样，只缩放非零系数对应的坐标，不缩放零系数对应的坐标。由定理 10.5，数出三个系数的符号即可：

| 参数 | 惯性三元组 |
| --- | --- |
| $t<-1$ | $(1,2,0)$ |
| $t=-1$ | $(1,1,1)$ |
| $-1<t<1$ | $(2,1,0)$ |
| $t=1$ | $(2,0,1)$ |
| $t>1$ | $(3,0,0)$ |

在 $t=-1$ 时，对角矩阵的核由 $v=w=0$ 给出。取 $u=\sqrt{2}$，逆变换得到 $(1,1,0)$，故由命题 10.6，零空间的一组基是 $\{(1,1,0)\}$。在 $t=1$ 时，核由 $u=w=0$ 给出。取 $v=\sqrt{2}$，得到零空间的一组基 $\{(1,-1,0)\}$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** 记 $q_A(x)=x^\mathsf{T}Ax$、$q_B(y)=y^\mathsf{T}By$。由于 $A$ 实对称，$B$ 也实对称，且对任意 $y\in\mathbb R^k$ 都有 $q_B(y)=q_A(Py)$。

若 $U$ 是 $q_B$ 的正定子空间，则 $P$ 在 $U$ 上为单射：若 $Py=0$，则 $q_B(y)=0$，而正定性要求这样的 $y\in U$ 只能是零向量。因此 $PU$ 与 $U$ 同维；对 $PU$ 的每个非零向量 $Py$，有 $q_A(Py)=q_B(y)>0$，故 $PU$ 是 $q_A$ 的正定子空间。由定理 10.5，$\dim U$ 不超过 $A$ 的正平方项数，对 $U$ 取最大维数即得第一个不等式。

若 $U$ 是 $q_B$ 的负定子空间，$Py=0$ 同样会给出 $q_B(y)=0$，所以 $P$ 在 $U$ 上仍是单射。此时 $PU$ 的每个非零向量满足 $q_A(Py)=q_B(y)<0$。对 $U$ 取最大维数，由定理 10.5 得第二个不等式。

例如取
$$
A=\begin{pmatrix}1&0\\0&-1\end{pmatrix},
\qquad P=\begin{pmatrix}1&0\\1&0\end{pmatrix}.
$$
$P$ 非零，但 $P(s,t)^\mathsf{T}=(s,s)^\mathsf{T}$，所以 $q_B(s,t)=s^2-s^2=0$。$A$ 的正、负平方项数都是 $1$，$B$ 的两项数都是 $0$。这里 $P$ 把整个空间送进一条取零值的直线，并不是一次可逆换基。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 若 $A$ 的惯性三元组为 $(p,m,r)$，把它在标准坐标中的二次型乘以 $-1$，就会交换正块与负块的符号，零块不变。因此 $-A$ 的惯性为 $(m,p,r)$。由定理 10.5，二者合同的充要条件是 $p=m$。

二者相似的充要条件是：对每个非零实数 $\lambda$，$\lambda$ 与 $-\lambda$ 作为 $A$ 的特征值出现的次数相同，未出现时次数计为零。事实上，$Ax=\lambda x$ 当且仅当 $(-A)x=-\lambda x$，而相似保持每个特征空间的维数，这给出必要性。由 10.2 节的实谱定理，$A,-A$ 都有正交归一的特征基，特征值的重数可在各自对角线上直接计数。若上述次数相同，连同不受变号影响的零特征值，两矩阵的对角线就能排成同一个 $D$。具体地，若 $Q_1^\mathsf{T}AQ_1=D=Q_2^\mathsf{T}(-A)Q_2$，则 $S=Q_1Q_2^\mathsf{T}$ 满足 $S^{-1}AS=-A$，这给出充分性。

取 $A=\operatorname{diag}(1,-2)$，其正负平方项各有一个，但特征值 $1$ 出现而 $-1$ 不出现，故 $A$ 与 $-A$ 合同而不相似。可取
$$
P=\begin{pmatrix}0&\sqrt{2}\\1/\sqrt{2}&0\end{pmatrix}.
$$
两列线性无关，且 $P$ 把 $(x,y)^\mathsf{T}$ 送到 $(\sqrt{2}y,x/\sqrt{2})^\mathsf{T}$。代入 $A$ 的二次型得到 $2y^2-x^2$，即 $-A$ 的二次型，因此 $P^\mathsf{T}AP=-A$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 由命题 10.3 和定理 10.5，可在标准坐标 $(a,b,c)\in\mathbb R^p\times\mathbb R^m\times\mathbb R^r$ 中写成 $q=\|a\|^2-\|b\|^2$。坐标变换是线性同构，所以在这些坐标中求出的子空间维数就是原空间中的维数。

1. 若 $q$ 在 $U$ 上非负，就把 $U$ 投影到 $(a,c)$ 坐标。一个向量若在投影的核中，便有 $a=c=0$；此时 $0\le q=-\|b\|^2$ 迫使 $b=0$。因此投影是单射，$\dim U\le p+r$。取 $b=0$、$a,c$ 任意，得到一个 $p+r$ 维、处处非负的子空间，故最大维数是 $p+r$。

2. 若 $q$ 在 $U$ 上恒为零，上面的投影仍是单射。投影到 $(b,c)$ 也为单射，因为若 $b=c=0$，则 $0=q=\|a\|^2$，只能有 $a=0$。因此 $\dim U\le\min(p+r,m+r)=r+\min(p,m)$。令 $k=\min(p,m)$，取
   $$
   a=(h,0_{p-k}),\qquad b=(h,0_{m-k}),\qquad
   h\in\mathbb R^k,\quad c\in\mathbb R^r,
   $$
   其中补在 $h$ 后面的都是零坐标。这个集合是一个线性子空间，$h,c$ 可独立选取，且能从向量的坐标中唯一读出，所以维数为 $k+r$。两块的平方和都是 $\|h\|^2$，故 $q$ 在这个子空间上恒为零，上界达到。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 由“线性映射”中的秩—零度公式，$N$ 的定义域为 $n$ 维，像为 $s$ 维，所以 $k_1=\dim\ker N=n-s$。又因 $N^2=0$，有 $k_2=k_3=n$。定理 11.8 给出：长度为 $2$ 的块有 $d_2-d_3=s$ 个，长度为 $1$ 的块有 $d_1-d_2=n-2s$ 个，没有更长的块。块数非负，所以 $2s\le n$。

反过来，对 $F^n$ 的标准基，令
$$
Ne_{2i}=e_{2i-1}\qquad(1\le i\le s),
$$
把其余基向量送到零。所有像都被 $N$ 送到零，所以 $N^2=0$；像空间的基是 $e_1,e_3,\ldots,e_{2s-1}$，所以秩为 $s$。当 $s=0$ 时这就是零映射，也包括 $n=0$ 的情形。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** $e_1+e_2,e_2+e_3,e_4+e_2$ 线性无关：在它们的线性组合中比较 $e_1,e_3,e_4$ 的坐标，就能分别确定三个系数。它们是 $e_4,e_5,e_6$ 的像，因此 $\ker N=\operatorname{span}(e_1,e_2,e_3)$。求 $\ker N$ 与 $\operatorname{im}N$ 的交时，$e_4+e_2$ 的系数必须为零，否则会留下非零的 $e_4$ 坐标。又因为 $N^2e_6=e_1+e_2$，其余基向量都被 $N^2$ 送到零，所以 $N^3=0$，且
$$
\begin{aligned}
D_1&=\operatorname{span}(e_1,e_2,e_3),\\
D_2&=\operatorname{span}(e_1+e_2,e_2+e_3),\\
D_3&=F(e_1+e_2),\qquad D_4=\{0\}.
\end{aligned}
$$

从 $D_3$ 的基 $e_1+e_2$ 开始，加入 $e_2+e_3$ 得到 $D_2$ 的基。再加入 $e_2$ 得到 $D_1$ 的基：若 $e_2$ 能用前两个向量表示，比较 $e_1,e_3$ 的坐标会迫使两个系数都为零，这是不可能的。按定理 11.7，依次取 $e_6,e_5,e_2$ 作这三个底向量的链顶，得到链基
$$
(e_1+e_2,\ e_4+e_2,\ e_6),\qquad (e_2+e_3,\ e_5),\qquad (e_2).
$$
它满足两个指定条件。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 记 $d_j=k_j-k_{j-1}$。如果这样的 $N$ 存在，由定理 11.8，$d_j$ 数的是长度至少为 $j$ 的链，因此 $d_j\ge d_{j+1}$。

反过来，若 $d_j$ 不增，对 $1\le j\le r$，令 $m_j=d_j-d_{j+1}$。这些数都是非负整数。因为 $d_{r+1}=0$，有
$$
\sum_{j=1}^r j m_j=\sum_{j=1}^r d_j=k_r-k_0=n.
$$
因此能把 $F^n$ 的一组基分成 $m_j$ 个长为 $j$ 的组（对每个 $1\le j\le r$）。定义 $N$ 把每组的第一个向量送到零，把组内其余向量送到前一个向量。所有组的长度至多为 $r$，故 $N^r=0$，且这些组就是 Jordan 链。按定理 11.8，第 $i$ 次核维数的增长量为 $\sum_{j=i}^r m_j=d_i$（$1\le i\le r$），第 $r+1$ 次为零。从 $k_0=0$ 逐项累加，得到指定的核维数。当 $n=0$ 时取空基，构造同样成立。

第一列的增长量是 $4,3,1,1,0$，满足条件；块长为 $4,2,2,1$。第二列的增长量是 $3,3,1,2,0$，第四次增长大于第三次，不可能出现。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 对一条 $N$ 的链 $(v_1,\ldots,v_\ell)$，由定义 11.2，$N^2$ 把 $v_1$ 和存在时的 $v_2$ 送到零，把 $v_i$（$i\ge 3$）送到 $v_{i-2}$。所以奇数位置组成一条 $N^2$ 的链，偶数位置非空时也组成一条，长度分别为 $\lceil\ell/2\rceil$ 和 $\lfloor\ell/2\rfloor$；长度为零的组不计。对定理 11.7 给出的链基逐条这样拆分，只是把原基向量重新排列，因此得到 $N^2$ 的链基。

在 $F^6$ 上分别取块对角矩阵
$$
\operatorname{diag}(J_4(0),J_2(0)),\qquad
\operatorname{diag}(J_3(0),J_3(0)).
$$
它们的块长分别为 $4,2$ 和 $3,3$。第一个映射平方后，原来的长为 $4$ 的链给出 $2,2$，长为 $2$ 的链给出 $1,1$；第二个映射平方后，两条长为 $3$ 的链各给出 $2,1$。两者平方的块长都是 $2,2,1,1$，且都有长为 $2$ 的块，所以平方都非零。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 若某组链基完整地包含这条链，则 $N^\ell$ 把这条链上的全部向量送到零。对其余基向量，按命题 11.3，反复施加 $N$ 仍留在其所在链的张成空间内。因此 $\operatorname{im}N^\ell$ 包含在其余链的张成空间中。基的线性无关性保证这个空间不含 $v_1$，故 $v_1\notin\operatorname{im}N^\ell$。

反过来，若 $v_1\notin\operatorname{im}N^\ell$，由引理 11.6，有 $v_1\in D_\ell$，但 $v_1\notin D_{\ell+1}$。在定理 11.7 的构造中扩充 $D_{\ell+1}$ 的基时，可以先加入 $v_1$，因为它不在已有基的张成空间中，然后再扩充到 $D_\ell$ 的基。对这个链底，直接选原来的 $v_\ell$ 作链顶：由定义 11.2，$N^{\ell-1}v_\ell=v_1$，并且 $N^{\ell-i}v_\ell=v_i$（$1\le i\le\ell$）。其余链仍按定理 11.7 构造，所以原链完整保留在所得的链基中。

若 $\ell$ 等于幂零指数 $r$，则 $\operatorname{im}N^\ell=\{0\}$，而 $v_1\ne 0$，所以这样的链总能原样保留。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 令 $B=T-3I$。计算得
$$
Bx=(x_2+x_4,x_3,0,0),\qquad B^2x=(x_3,0,0,0),\qquad B^3x=0.
$$
因此
$$
\begin{aligned}
\ker B&=\{x\in\mathbb R^4:x_2+x_4=0,\ x_3=0\},\\
\ker B^2&=\{x\in\mathbb R^4:x_3=0\},\\
\ker B^3&=\mathbb R^4.
\end{aligned}
$$
按定义 12.2，$G_3(T)=\mathbb R^4$。记标准基为 $e_1,e_2,e_3,e_4$。由于 $Be_3=e_2$、$Be_2=e_1$、$Be_1=0$，可以取长度为三的链 $(e_1,e_2,e_3)$。又有 $B(e_4-e_2)=0$，所以取 $(e_4-e_2)$ 为一条长度为一的链。第四个向量的第四坐标为 $1$，而前三个向量的第四坐标全为零，故这四个向量构成一组基。在这组基下，
$$
[T]_{(e_1,e_2,e_3,e_4-e_2)}
=\begin{pmatrix}
3&1&0&0\\
0&3&1&0\\
0&0&3&0\\
0&0&0&3
\end{pmatrix}.
$$

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 特征多项式已经在实域上分裂。由定理 12.6，$G_1(T)$ 的维数为 $6$，$G_{-2}(T)$ 的维数为 $3$。被 $T-\lambda I$ 的某次幂消去的向量都在 $G_\lambda(T)$ 中，所以题给的核维数可直接用于相应限制映射的块计数。

对特征值 $1$，块总数为 $3$，大小至少为 $2$ 的块有 $5-3=2$ 个。于是一个块的大小为 $1$，另两个块的大小都至少为 $2$，且和为 $6-1=5$。它们只能是 $3$ 和 $2$。对特征值 $-2$，有两个块，大小之和为 $3$，所以大小为 $2$ 和 $1$。全部块是
$$
J_3(1),\quad J_2(1),\quad J_1(1),\quad J_2(-2),\quad J_1(-2).
$$

在 $G_1(T)$ 上，$T+2I$ 在链基下为对角线全是 $3$ 的上三角矩阵，因而可逆。故乘积在该分量上为零，当且仅当 $(T-I)^r$ 在其上为零。最长的链长为 $3$，其末向量在作用两次后仍非零，故须且只须 $r\ge 3$。在 $G_{-2}(T)$ 上，$T-I$ 的限制同理可逆，其矩阵对角线全是 $-3$；而 $T+2I$ 对应的最长链长为 $2$，故须且只须 $s\ge 2$。由定理 12.4 的直和，答案是全部满足 $r\ge 3,\ s\ge 2$ 的整数对。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 按定理 12.4，$(T-I)^2$ 在 $G_1(T)$ 上为零；$T+I$ 在 $G_{-1}(T)$ 上为零，所以 $(T-I)^2$ 在后者上等于 $4I$。因此
$$
P_{-1}=\tfrac14(T-I)^2,\qquad P_1=I-\tfrac14(T-I)^2.
$$
这两个多项式的次数都不超过二。在 $G_1(T)$ 上写 $T=I+B$，其中 $B$ 是 $T-I$ 在该空间上的限制，满足 $B^2=0$。由二项公式，$(I+B)^m=I+mB$，对 $m=0$ 也成立。在 $G_{-1}(T)$ 上，$T=-I$，所以 $T^m=(-1)^mI$。先用投影取出各分量，再分别作用，得到
$$
T^m=P_1+m(T-I)P_1+(-1)^mP_{-1}\qquad(m\ge 0).
$$

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** 零维时只有零映射，结论成立。否则，对 $D$ 的任一特征值 $\mu$，记 $E_\mu=\ker(D-\mu I)$。若 $v\in E_\mu$，则 $D(Mv)=M(Dv)=\mu Mv$，故 $Mv\in E_\mu$。因而可以在 $E_\mu$ 上反复作用 $T-\mu I$，而它在这个子空间上的限制正是 $M$ 的限制。若 $M^h=0$，则 $(T-\mu I)^h v=0$ 对每个 $v\in E_\mu$ 都成立。按定义 12.2，$E_\mu\subseteq G_\mu(T)$。又因为 $E_\mu\ne\{0\}$，由命题 12.3 可知 $\mu$ 也是 $T$ 的特征值。

现在任取 $v\in G_\lambda(T)$。由于 $D$ 可对角化，把 $D$ 的一组特征向量基按特征值归组，可将 $v$ 写成各个 $E_\mu$ 中向量之和。每项属于相应的 $G_\mu(T)$。由定理 12.4 的直和唯一性，只有 $\mu=\lambda$ 的项可能非零，故 $Dv=\lambda v$。这说明 $D$ 在每个广义特征空间上都等于命题 12.7 构造的 $S$，于是 $D=S$，$M=T-D=N$。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** 由 $tI-A$ 的第一列展开，$\chi_T(t)=(t-2)(t^2+1)$，故实特征值只有 $2$。对向量 $(x,y,z)^{\mathsf T}$，$A-2I$ 对最后两个坐标的作用不依赖于 $x$，由矩阵
$$
C=\begin{pmatrix}-2&-1\\1&-2\end{pmatrix}
$$
给出。反复作用 $A-2I$ 共 $k$ 次，最后两个坐标就是 $C^k(y,z)^{\mathsf T}$。由于 $\det C=5$，这个坐标对只有在 $y=z=0$ 时才能归零。反过来，$A-2I$ 消去第一坐标轴上的每个向量。因此 $G_2(T)=\mathbb R(1,0,0)^{\mathsf T}$，它只有一维，不是 $\mathbb R^3$。

在 $\mathbb C$ 上，特征多项式有三个互异根 $2,i,-i$，所以定理 12.4 表明三个广义特征空间就是普通特征空间，且它们构成直和。对 $2$ 取 $e_1=(1,0,0)^{\mathsf T}$；对 $\lambda=i,-i$ 取
$$
v_\lambda=(1,\lambda-2,-\lambda(\lambda-2))^{\mathsf T}.
$$
由于 $\lambda^2=-1$，直接代入有
$$
Av_\lambda=(\lambda,\lambda(\lambda-2),\lambda-2)^{\mathsf T}
=\lambda v_\lambda.
$$
因此 $e_1,v_i,v_{-i}$ 是三个不同直和分量中的非零向量，线性无关，构成 $\mathbb C^3$ 的一组 Jordan 基。相应矩阵为 $\operatorname{diag}(2,i,-i)$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** $e_1,Te_1,T^2e_1$ 就是 $e_1,e_2,e_3$，构成循环基。$T^3e_1=2e_1$，且前三个向量无关，故 $e_1$ 的最小关系为 $t^3-2$，从循环性知 $m_T=\chi_T=t^3-2$。若有有理特征值，则它是 $t^3-2$ 的有理根。若该根写成互素整数 $a/b$（$b>0$），有 $a^3=2b^3$。左侧中因子 $2$ 的指数是 $3$ 的倍数，右侧是 $1$ 模 $3$，矛盾。故没有有理特征值。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 对 $v=(a,b)$，$Tv=(2a,3b)$，两向量作列得行列式 $3ab-2ab=ab$。所以恰在 $a,b$ 都非零时，$v,Tv$ 构成循环基。若有一个坐标为零，整条轨道都在相应坐标轴上，不可能张成全空间。例如 $v=(1,1)$、$Tv=(2,3)$ 就是一个循环基。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 取两个伴随块各自的第一标准向量，组成直和向量 $v=(e_1,e_1)$。多项式要消去 $v$，必须在两块分别被 $p^2$ 与 $q$ 整除。因 $p$ 与 $q$ 互素，等价于被 $p^2q$ 整除。故 $m_v=p^2q$，次数为 $5$，正是空间维数。于是 $v,Tv,\ldots,T^4v$ 是循环基，在这个基中矩阵就是 $C(p^2q)$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** $e_-(t)=(t-1)^2/4$ 对模 $(t-1)^2$ 的余数为零，而在 $t=-1$ 的值为一，所以对模 $t+1$ 的余数为一。令 $e_+(t)=1-e_-(t)$，则相反地模 $(t-1)^2$ 为一、模 $t+1$ 为零。故 $(T-I)^2/4$ 是到 $\ker(T+I)$ 的投影，$I-(T-I)^2/4$ 是到 $\ker(T-I)^2$ 的投影。因两个余数条件覆盖 $m_T$ 的互素因子，这两个算子确为幂等、互相乘为零且和为 $I$。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 两块都被 $p^2$ 消去，而大块的第一标准向量没有更短的关系，所以 $m_T=p^2$。其次数 $2\deg p$ 小于空间维数 $3\deg p$，故不存在循环向量。在小块取第一标准向量、大块分量取零，最小关系是 $p$；在大块取第一标准向量、小块分量取零，最小关系是 $p^2$，分别实现两个次数。也可以在大块的多项式模型 $F[t]/(p^2)$ 中用 $p$ 的剩余类实现前一种，因为恰在乘子的多项式被 $p$ 整除时乘积为零。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** $tI-J$ 的项中有 $-1$，故 $\Delta_1=1$。其行列式为 $(t-\lambda)^2$，故 $\Delta_2=(t-\lambda)^2$。两个不变因子为 $1$ 与 $(t-\lambda)^2$，相应的伴随标准形只有一个块
$$
C((t-\lambda)^2)=\begin{pmatrix}0&-\lambda^2\\1&2\lambda\end{pmatrix}.
$$
公式在特征二仍成立，此时 $2\lambda=0$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 先把 $C(p^2)$ 与 $C(q^2)$ 合并：两个第一标准向量之和的最小关系是 $\operatorname{lcm}(p^2,q^2)=p^2q^2$，次数等于这两个块的空间维数之和，所以确实合成 $C(p^2q^2)$。此时保留 $C(p)$，因为 $p$ 整除 $p^2q^2$，列表 $(p,p^2q^2)$ 已是有理标准形。若将最后两块再合成一条，最小关系仍是 $p^2q^2$，不能覆盖总维数又多出 $\deg p$ 的空间，故不能再合并。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 在 $R/(f_i)$ 中，$g$ 的剩余类被乘 $p^j$ 消去等价于 $f_i\mid p^j g$，还等价于 $f_i/\gcd(f_i,p^j)\mid g$。令 $d_i=\gcd(f_i,p^j)=p^{\min(j,e_i)}$，乘 $f_i/d_i$ 给从 $R/(d_i)$ 到这个核的同构：它生成所需倍数，并且核恰是 $(d_i)$。所以每块核维数为 $\deg d_i$，求和得所述公式。对 $j\ge1$，将相邻两式相减，有
$$
\frac{\dim\ker p(T)^j-\dim\ker p(T)^{j-1}}{\deg p}
=\#\{i:e_i\ge j\},
$$
因为每个 $\min(j,e_i)-\min(j-1,e_i)$ 恰为该条件的指示量。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** $t,t+1$ 的最大公因子为 $1$，故 $\Delta_1=1$；$\det P=t^3$，故 $\Delta_2=t^3$。显式操作也可做到：第二列减第一列，得到 $\begin{pmatrix}t&1\\0&t^2\end{pmatrix}$；交换列得到 $\begin{pmatrix}1&t\\t^2&0\end{pmatrix}$；第二行减第一行的 $t^2$ 倍，再从第二列减第一列的 $t$ 倍，成为 $\operatorname{diag}(1,-t^3)$。最后将第二行乘 $-1$，标成首一的 $\operatorname{diag}(1,t^3)$。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 整除链等价于每个不可约因子的指数各自非降。特征多项式给出两列指数的总和分别为 $5,3$，最小多项式给出末项指数分别为 $3,2$。因此 $p$ 的正指数序列只能是 $(2,3)$ 或 $(1,1,3)$，$q$ 的只能是 $(1,2)$。把各序列的末端对齐，不足处在前面补零（不能有双方都为零的位置，因为只列非单位因子），得到恰两个列表：
$$
(p^2 q,\ p^3 q^2),\qquad (p,\ p q,\ p^3 q^2).
$$
对每个列表取相应的伴随块直和，它已经满足整除链，特征多项式和最小多项式分别由乘积与末项给出，确实实现要求。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 取 $q_1=(-1,1)^\top/\sqrt2$，它是 $-1$ 的单位特征向量；补 $q_2=(1,1)^\top/\sqrt2$。由 $Aq_1=-q_1$ 和 $Aq_2=(5,-1)^\top/\sqrt2$，得 $q_1^\top Aq_2=-3$、$q_2^\top Aq_2=2$，所以 $Q^\top A Q=\begin{pmatrix}-1&-3\\0&2\end{pmatrix}$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 三个非零元素的模都为一，所以 $\|A\|_F^2=3$；两个特征值都是 $1$，模平方之和是 $2$。差等于 $1$，是严格上三角元素 $i$ 的模平方，故 $A$ 不正规，不能酉对角化。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 写 $\theta=\pi/8$，第一对角元是 $2\cos^2\theta-2\sin\theta\cos\theta=1+\cos2\theta-\sin2\theta=1$，由迹为二第二个也是一。行列式为三，因此若非对角元为 $b,c$，有 $1-bc=3$，得 $bc=-2$。二阶特征方程为 $(z-1)^2+2=0$，谱即 $1\pm i\sqrt2$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 写 $A=(1/2)I+N$，其中 $N^2=0$ 且 $Ne_2=4e_1$。二项式展开给 $A^k e_2=4k2^{1-k}e_1+2^{-k}e_2$。两项最终都趋零，但 $k=1$ 时输出的长度是 $\sqrt{16+1/4}>1$，输入长度是一，所以第一步已经放大，原因是非对角项不受对角特征值单独控制。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 特征多项式 $z^2+1$ 没有实根，而实上三角矩阵的对角线全是实特征值，故实正交上三角化不可能。复向量 $(1,-i)^\top/\sqrt2$ 和 $(1,i)^\top/\sqrt2$ 分别对应 $i$ 与 $-i$，用共轭内积检查它们相互正交且范数各为一。它们组成的酉矩阵将 $A$ 对角化。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 题解。** 令 $w=(1,1)^\top/\sqrt2$、$v=(1,2,0)^\top/\sqrt5$，则 $A=\sqrt{10}\,vw^\top$。因此 $P=\sqrt{10}\,ww^\top$、$U=vw^\top$，后者把 $w$ 映成 $v$ 并杀掉 $w^\perp$。取 $w_\perp=(1,-1)^\top/\sqrt2$，它可映到与 $v$ 正交的 $e_3$；于是 $x\mapsto v(w^\top x)+e_3(w_\perp^\top x)$ 在两条正交方向上保持长度，是一个所求延拓。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 题解。** $A^\top A=\operatorname{diag}(1,4)$，所以 $P=\operatorname{diag}(1,2)$，$Q=\begin{pmatrix}0&1\\1&0\end{pmatrix}$。$Q$ 为可逆情形唯一的最近正交矩阵，平方距离 $0^2+1^2=1$。它翻转取向；在最小奇异值对应的第一坐标反向一次，得 $W=Q\operatorname{diag}(-1,1)=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，其平方距离为 $5=1+4\cdot1$，达到保取向下界。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 题解。** $P=A$，其像是第一坐标线，部分等距在该线上为恒等、在其余坐标上为零。所有最近酉矩阵恰有块形式 $\operatorname{diag}(1,W_0)$，其中 $W_0$ 为二阶酉矩阵；平方距离为 $(3-1)^2+(0-1)^2+(0-1)^2=6$。要求实正交保取向时，$W_0$ 改为任意二阶实旋转，距离仍为六。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 题解。** 在 $(1,1)^\top/\sqrt2$ 与 $(1,-1)^\top/\sqrt2$ 上，$A$ 的特征值分别是 $3,-1$，故 $P$ 的特征值为 $3,1$，$Q$ 的特征值为 $1,-1$。转回标准基，$P=\begin{pmatrix}2&1\\1&2\end{pmatrix}$、$Q=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，直接块乘即得 $QP=\begin{pmatrix}1&2\\2&1\end{pmatrix}=A$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 题解。** 极分解给 $P=\operatorname{diag}(4,2,1/2)$、$Q=\operatorname{diag}(1,1,-1)$。$Q$ 的行列式为负，要保取向就在最小奇异值的第三坐标再反向一次，得到 $W=I$。不要求取向时平方距离为 $9+1+1/4=41/4$；要求后为 $9+1+9/4=49/4$，恰多 $2=4(1/2)$。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 题解。** 一个简单张量 $u\otimes v$ 的四个坐标组成矩阵 $uv^T$，其列都与 $u$ 成比例，秩至多为一。所给张量的坐标矩阵为二阶恒等，秩二，所以不是简单张量。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 题解。** 秩为 $2\cdot1=2$，定义域维数为 $3\cdot4=12$，所以核维数为十。两个核项的维数是 $1\cdot4=4$ 与 $3\cdot3=9$；用证明中的四部分分解，两项的交恰为 $\ker A\otimes\ker B$，维数三，故和的维数也是 $4+9-3=10$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 题解。** 逐一配对得 $3\cdot4=12,3\cdot2=6,1\cdot4=4,1\cdot2=2$。算子范数是最大的正奇异值 $12$，等于两因子算子范数之积。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 题解。** $AX=(7,-2,4)$，右乘 $B^T$ 得 $(2,5)$。列展开为 $(1,3,0,-1,2,1)^T$，而 $B\otimes A$ 的两行为 $(0,0,1,2,1,2)$ 和 $(1,2,1,2,0,0)$。乘积为 $(2,5)^T$，正是结果的列展开。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 题解。** 取 $A=X=1,B=i$，则 $AXB^*=-i$。如果误用 $B\otimes A$，会给 $i$。正确的是将 $B^*=(\bar B)^T$ 代入原转置公式，得到 $(\bar B\otimes A)\operatorname{vec}X=-i$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 题解。** 按 $(12),(13),(23)$ 顺序，三个子式为 $2,-1,-2$，故面积为 $\sqrt{4+1+4}=3$。两向量范数平方分别是 $2,5$，内积为 $-1$，Gram 行列式为 $2\cdot5-(-1)^2=9$，开方同样是 $3$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 题解。** $AB=\bigl(\begin{smallmatrix}2&-2\\1&-1\end{smallmatrix}\bigr)$，行列式为零。对中间索引 $(12),(13),(23)$，$A$ 的子式依次为 $1,1,-1$，$B$ 的为 $1,-2,-1$，三个乘积是 $1,-2,1$，和为零。这里每项都可非零，行列式仍会因为符号抵消而消失。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 题解。** 前两个奇异值是 $5,3$，最大面积增益为 $15$，由 $e_1,e_2$ 取得。$e_1,e_3$ 的像仍正交，边长为 $5,2$，面积增益为 $10$，低于最大值。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 题解。** 在行列式的列多线性展开中，选集合 $I$ 的 $k$ 列取自 $tA$，其余列取自恒等矩阵。按这些恒等列展开，留下同一个 $I$ 的行列索引，符号为正，贡献 $t^k\det A_{I,I}$。求和正是外幂矩阵的对角和；$k=0$ 时为一。若 $r=\operatorname{rank}A$，恰有 $r$ 个正奇异方向，非零外幂方向来自它们的所有 $k$ 元组，所以秩为 $\binom rk$（$k>r$ 时为零）。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 题解。** 由外幂的复合性和算子范数的次乘性，$\|\bigwedge^k(AB)\|_{\rm op}\le\|\bigwedge^k A\|_{\rm op}\|\bigwedge^k B\|_{\rm op}$；用定理 18.3 读三个范数即得。取 $A=\operatorname{diag}(3,1)$、$B=\operatorname{diag}(1,3)$，则 $AB=3I$，$k=1$ 时左为 $3$、右为 $9$；$k=2$ 两侧均为 $9$。满维外幂是一维，恰是行列式取绝对值。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1。** 保留 $7,4$，余下奇异值为 $2,1$。由定理 19.2，算子范数的最小误差是 $2$，Frobenius 范数是 $\sqrt{2^2+1^2}=\sqrt5$，而 $S_1$ 是 $2+1=3$。$A_2=\operatorname{diag}(7,4,0,0)$ 同时达到它们。因第二、第三奇异值间有严格间隔，定理 19.3 给这个 Frobenius 最佳矩阵唯一；这里没有从误差值本身推断其他两种范数的唯一性。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2。** 取任意单位向量 $q\in\operatorname{span}(e_2,e_3)$，并令 $P=e_1e_1^*+qq^*$。定理 19.3 要求保留 $e_1$、舍弃 $e_4$，并在二重特征空间里留一维，故全部最佳矩阵是
$$
B=PA=5e_1e_1^*+3qq^* .
$$
相位不同而张成同一直线的 $q$ 给同一个投影；例如在实数上 $q$ 与 $-q$ 重复，在复数上乘单位复数也重复。若直线不同，则 $qq^*$ 不同，$B$ 也不同。舍去的奇异值为 $3,1$，最小误差 $\sqrt{10}$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3。** 对这族候选，误差矩阵为 $\operatorname{diag}(4-b,2)$，故算子范数为 $\max(|4-b|,2)$。定理 19.2 给全局最小值二，于是该族恰在 $|4-b|\le2$，即 $2\le b\le6$ 时最佳。Frobenius 平方误差为 $(4-b)^2+4$，而全局最小平方误差为四，所以只有 $b=4$ 两种范数都最佳。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4。** 若只读算子范数，则最佳下界是 $\sigma_2(A)=4$，只能直接推出至少一条奇异轴不短于四。取 $j=2$ 的式（19.2）则给 $\sigma_2(A-B)\ge\sigma_3(A)=2$，从而确认还有第二条长度不小于二的轴。取 $B=6u_1v_1^*$ 正好删掉原来最长的项，其余谱为 $4,2,0$，故两条下界同时达到。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5。** 算子范数只读尾部的最大值。秩至多一时这仍至少是四；秩二时可做到三，故最低是二。Frobenius 范数把尾部合在一起，秩二的最好误差为 $\sqrt{3^2+2^2+1^2}=\sqrt{14}>3$，而秩三时为 $\sqrt{2^2+1^2}=\sqrt5<3$，故必须至少为三。一个是最坏单方向损失，一个是所有方向的平方损失之和，因此对同一个数值阈值给出不同的预算。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1。** 阈值一与 $5,2,0.3,0.1$ 的距离分别为 $4,1,0.7,0.9$，均严格大于 $0.2$，故命题 20.1 保证数值秩始终为二。在阈值 $0.3$ 处，未扰动时因采用严格大于，只计前两项。取扰动 $\operatorname{diag}(0,0,0.2,0)$，其算子范数刚好为 $0.2$，第三项变为 $0.5$，数值秩变为三。正好贴着阈值的项，没有正的扰动余量。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2。** 以 $e_1,e_2$ 为输出基，$f_1,f_2,f_3$ 为输入基。正负谱分别由 $(e_1,\pm f_1)/\sqrt2$、$(e_2,\pm f_2)/\sqrt2$ 给出，是 $\pm3,\pm1$，另一个特征向量 $(0,f_3)$ 给零。五个向量规范正交，已是全基。因为 $f_3\in\ker A$，与它相配的输出是零，没有正长度可再分成一对非零正负特征值；矩形差额恰表现为零特征方向。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3。** 奇异值按序都为 $1+\delta,1$，没有任何改变量。差矩阵为 $\operatorname{diag}(-\delta,\delta)$，算子范数为 $\delta$；原谱间隔 $g=\delta$，所以不满足式（20.3）的 $\varepsilon<g$。第一左、右方向都从 $e_1$ 换到 $e_2$，夹角为 $\pi/2$。让 $\delta$ 任意小仍有这一换位，说明要把误差和间隔比较，而不是只说绝对误差小。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4。** $\widetilde A$ 的两个特征值为 $(5\pm\sqrt{10})/2$，均为正，所以第一奇异方向就是第一特征方向。令其在第一象限与 $e_1$ 夹角 $\theta$，旋转消去非对角元给 $\tan(2\theta)=2(1/2)/(4-1)=1/3$，其中 $0<2\theta<\pi/2$。因此
$$
\sin\theta=\sqrt{\frac{1-3/\sqrt{10}}2}\approx0.1602 .
$$
这里 $g=3$、$\varepsilon=1/2$。忽略式（20.4）左侧右空间项，只保留左空间误差，就得上界 $\sqrt2/(5)\approx0.2828$，大于实际值。本例因矩阵正定且对称，左右距离相同，若两项一起用还可将上界除以 $\sqrt2$，得 $1/5$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5。** 投影 $P$ 与 $H=\mathcal H(A)$ 交换；在 $\operatorname{im}(I-P)$ 上，$H$ 的所有特征值 $\lambda$ 都不超过 $b$，所以 $|\,\lambda-\alpha\,|\ge\alpha-b>0$。在其规范正交特征基中逐坐标平方相加，得到
$$
(\alpha-b)\|(I-P)w\|\le
\|(H-\alpha I)(I-P)w\|
=\|(I-P)(H-\alpha I)w\|\le\|(H-\alpha I)w\|.
$$
对题中例子，$P$ 的像由 $w_1^+$ 张成，$b=2$，故左端脱离长度为 $1/2$。残差为 $(2-5)w_2^+/2$，范数为 $3/2$，除以 $5-2$ 同样给 $1/2$。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 展开 $(A+E)^3$ 的一次项得到 $A^2E+AEA+EA^2$。在 $(\lambda,\mu)$ 谱块上，它的系数为 $\lambda^2+\lambda\mu+\mu^2$；对 $\lambda\ne\mu$，恰等于 $(\lambda^3-\mu^3)/(\lambda-\mu)$，对 $\lambda=\mu$，则等于 $3\lambda^2=f'(\lambda)$。剩下的项至少含两个 $E$，其范数为 $O(\|E\|_{\rm op}^2)$。三个一次项一般不能合成 $3A^2E$，因为 $A$ 与 $E$ 未必对易。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 从 (21.2) 取迹，余量仍为 $o(\|E\|_{\rm op})$，因为固定维数下 $|\operatorname{tr}Z|\le n\|Z\|_{\rm op}$。当 $\lambda\ne\mu$，$\operatorname{tr}(P_\lambda E P_\mu)=\operatorname{tr}(P_\mu P_\lambda E)=0$。当 $\lambda=\mu$，该迹等于 $\operatorname{tr}(P_\lambda E)$。故导数的迹为 $\sum_\lambda f'(\lambda)\operatorname{tr}(P_\lambda E)=\operatorname{tr}(f'(A)E)$。矩阵的非对角块差商仍然存在，只是在取迹时被投影的正交性消去了。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 对角块用 $f'(1)=1,\ f'(4)=1/4$。两个非对角块用 $[f(4)-f(1)]/(4-1)=(\log4)/3$，故
$$
L_{\log}(A)[E]=
\begin{pmatrix}
E_{11}&(\log4)E_{12}/3\\
(\log4)E_{21}/3&E_{22}/4
\end{pmatrix}.
$$
若用 $f'(A)E$，上、下非对角元分别乘以 $1$ 与 $1/4$。当 $E_{12}\ne0$ 且 $E$ 是 Hermitian 时，两值不再互为共轭，不可能是这个 Hermitian 矩阵函数的导数。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 标量不等式 $\big||s|-|t|\big|\le|s-t|$ 使 (21.3) 的 $K=1$ 适用。若 $A\mapsto |A|$ 在零处有一个实线性导数 $L$，对非零 Hermitian 方向 $E$，取正数 $t\downarrow0$ 得 $|tE|/t=|E|$，所以 $L(E)=|E|$。换成方向 $-E$，仍得 $L(-E)=|E|$；线性性却要求 $L(-E)=-L(E)$，矛盾。范数 Lipschitz 与零谱处的可微性是两件事。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 记 $E=\begin{pmatrix}U&v\\v^*&e\end{pmatrix}$，其中 $U$ 为 $2\times2$、$e$ 为标量，取 $q=f^{[1]}(\lambda,\mu)$。则
$$
L_f(A)[E]=
\begin{pmatrix}f'(\lambda)U&qv\\ qv^*&f'(\mu)e\end{pmatrix}.
$$
若在前两个坐标换酉基 $W$，新表示为 $U'=W^*UW,\ v'=W^*v$、$e'=e$。套入同一公式后所得上方块和交叉块只是原来的 $W^*\,(\cdot)\,W$ 与 $W^*(\cdot)$，即整个导数矩阵按 $\operatorname{diag}(W,1)$ 作酉换基。线性映射本身不依赖那一重谱空间的具体基。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** $S=\operatorname{diag}(2,3)$，因此 Sylvester 映射在对角元上分别乘 $4,6$，在每个非对角元上乘 $5$。故
$$
X=\begin{pmatrix}1/4&4/5\\4/5&-1/3\end{pmatrix}.
$$
$SX+XS$ 的对应项依次为 $4(1/4)=1$、$5(4/5)=4$、$5(4/5)=4$、$6(-1/3)=-2$，正好得到 $E$。这也显示非对角元的分母必须同时取两边的特征值。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 此处 $s=\sqrt a,t=\sqrt b$，还知道 $\|A-B\|_{\rm op}=|a-b|$，因为第二坐标差为零。第一条的左边为 $|\sqrt a-\sqrt b|$，等于 $|a-b|/(\sqrt a+\sqrt b)$，所以取等。第二条的左边为 $|a^{-1/2}-b^{-1/2}|=|\sqrt a-\sqrt b|/(\sqrt a\sqrt b)=|a-b|/[st(s+t)]$，也取等。所以不必构造非对易例子，两个估计的常数已经由标量差决定。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 代入 $S^{-1}=\operatorname{diag}(1/2,1/3)$ 与前题的 $X$，得到
$$
-S^{-1}XS^{-1}=
\begin{pmatrix}
-1/16&-2/15\\
-2/15&1/27
\end{pmatrix}.
$$
对 $f(t)=t^{-1/2}$，有 $f^{[1]}(4,9)=(1/2-1/3)/(4-9)=-1/30$；乘以原方向的对应项 $4$，得 $-2/15$，与 Sylvester 再逆矩阵求导的结果相同。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 由 (22.1)，对任意向量 $v$，
$$
v^*Xv=\int_0^\infty (e^{-uS}v)^* E(e^{-uS}v)\,du .
$$
若 $E\succeq0$，被积量非负。若 $E\succ0$ 且 $v\ne0$，由于 $e^{-uS}$ 每个有限 $u$ 都可逆，被积量处处严格正；在 $u=0$ 附近连续，所以积分严格正。证明只用了同一矩阵分别从两边做合同变换，不要求它与 $E$ 对易。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 取一维 $A=\delta$、$B=0$，其中 $0<\delta\le1$。平方根差为 $\sqrt\delta$，正好等于 (22.4) 的右边。如果存在固定的 $C$ 使 $\sqrt\delta\le C\delta^\alpha$，就有 $\delta^{1/2-\alpha}\le C$ 对全部这种 $\delta$ 成立；当 $\alpha>1/2$，令 $\delta\downarrow0$ 矛盾。由此精确指出，失去离零的距离后，即使在有界半正定矩阵集内，也不能统一改回较高的误差幂次。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**习题 23.1 解。** 加相同的 $\varepsilon I$ 不改变 $B-A$，故原序不变。平方差变为
$$
(B+\varepsilon I)^2-(A+\varepsilon I)^2
=\begin{pmatrix}6+2\varepsilon&5+2\varepsilon\\5+2\varepsilon&4+2\varepsilon\end{pmatrix}.
$$
令 $s=2\varepsilon$，行列式是 $(6+s)(4+s)-(5+s)^2=-1$。在 $\varepsilon=0$，向量 $(3,-4)^T$ 的平方差二次型为 $54-120+64=-2<0$。所以连两输入都严格正定且对角加量任意大，也不能普遍挽救平方保序。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**习题 23.2 解。** 对每个 $t>0$，$tI+A$ 与 $tI+B$ 都严格正定，且后者严格较大。逆反序命题的严格形式给 $(tI+A)^{-1}-(tI+B)^{-1}\succ0$。因此
$$
B(tI+B)^{-1}-A(tI+A)^{-1}
=t\{(tI+A)^{-1}-(tI+B)^{-1}\}\succ0.
$$
对任一固定非零向量取二次型，这是每个 $t>0$ 都正的连续函数；乘正权积分仍严格为正。若只知 $A\preceq B$，则如 $A=\operatorname{diag}(1,0)$、$B=\operatorname{diag}(2,0)$，第二方向在两输入与输出上都仍为零，故不能保证严格。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**习题 23.3 解。** $U=A+B=\begin{pmatrix}4&1\\1&3\end{pmatrix}$，逆为 $\tfrac1{11}\begin{pmatrix}3&-1\\-1&4\end{pmatrix}$。由局部最小值计算，也可将并联和写为 $A-AU^{-1}A$，从而
$$
A:B=\frac1{11}\begin{pmatrix}10&2\\2&7\end{pmatrix}.
$$
对题给 $x$ 有 $Bx=(4,5)^T$，最优 $y=U^{-1}Bx=(7,16)^T/11$，$z=x-y=(4,6)^T/11$。逐项代价为 $354/121$ 和 $152/121$，总和是 $46/11$；直接算 $x^T(A:B)x=(10+8+28)/11$ 同样为 $46/11$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**习题 23.4 解。** 任取 $x=(x_1,x_2)^T$，令 $y=(0,x_2+x_1)^T$、$z=(x_1,-x_1)^T$，则 $y+z=x$。$Ay=0$，且 $Bz=0$，所以代价为零，说明并联二次型恒为零。另一方面，两个值域是 $\operatorname{span}\{(1,0)^T\}$ 与 $\operatorname{span}\{(1,1)^T\}$，交集为零；(23.3) 也给 $A:B=0$。输入各自不为零，只是没有共同的代价方向。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**习题 23.5 解。** 写 $T=(A+B)^\dagger B$。对未正则化的问题，$y_0=Tx,z_0=(I-T)x$ 是一组最优分拆。加上 $\varepsilon I$ 后，每组分拆只增加 $\varepsilon(\|y\|^2+\|z\|^2)$，故最小代价不降；用原最优分拆作新问题的候选又得
$$
0\le x^T(A_\varepsilon:B_\varepsilon-A:B)x
\le\varepsilon\bigl(\|Tx\|^2+\|(I-T)x\|^2\bigr).
$$
因此对所有单位向量右侧至多为 $\varepsilon(\|T\|_{\mathrm{op}}^2+\|I-T\|_{\mathrm{op}}^2)$。由于差为半正定，这也是其算子范数的上界，给出线性趋近。证明不曾要求 $U^\dagger$ 是可逆矩阵。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**习题 24.1 解。** 例中 $A^{-1}=\operatorname{diag}(1/4,1)$、$B^{-1}=\tfrac1{25}\begin{pmatrix}17&-11\\-11&13\end{pmatrix}$，所以
$$
2(A^{-1}+B^{-1})^{-1}
=\frac1{61}\begin{pmatrix}152&44\\44&93\end{pmatrix}.
$$
从几何平均 $X$ 减去调和平均，差为 $\tfrac1{61}\begin{pmatrix}31&17\\17&29\end{pmatrix}$，第一主元素正，未缩放行列式 $31\cdot29-17^2=610>0$，故严格正定。再算 $\det X=5,\ \det A=4,\ \det B=25/4$，所以 $\sqrt{\det A\,\det B}=5$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**习题 24.2 解。** 第一坐标两输入皆一，三种平均在这里都是一。第二坐标上，调和、几何、算术依次为 $2/(1/4+1/16)=32/5,\ \sqrt{4\cdot16}=8,\ (4+16)/2=10$。所以三矩阵分别是 $\operatorname{diag}(1,32/5)$、$\operatorname{diag}(1,8)$ 与 $\operatorname{diag}(1,10)$。相邻差都是第一对角元为零、第二对角元为正，沿第一坐标轴取等，而沿其他非零且含第二坐标分量的方向严格。它们不是整矩阵相等，也不是严格正定差。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**习题 24.3 解。** Schur 补给可行条件 $I_2-X^2\succeq0$。因 $X$ 对称，等价于它的每个特征值都在 $[-1,1]$，又等价于 $-I_2\preceq X\preceq I_2$。所以 $X=\operatorname{diag}(-1,1)$ 虽有负特征值仍可行，最大元为 $I_2$。$X=0$ 显然也可行；若误设为方程 $X^2=I_2$，就会排除它。平方等式只是最大元达到边界时的一条性质，不是全部可行集的刻画。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**习题 24.4 解。** 统一用 $A^{-1/2}$ 作合同，令 $C=A^{-1/2}BA^{-1/2}$。左端两输入变成 $C^s$ 与 $C^u$，共享同一份正交谱分解。故它们的加权几何平均等于 $(C^s)^{1-t}(C^u)^t=C^{s(1-t)+ut}$。搬回原坐标，就是所求的 $(A,B)$ 中间点。观测到这两输入在归一化后是同一张矩阵的幂，才可以相加指数；对四个任意矩阵不会同时落在这个一参数族里，不能把这个证明当一般的结合律。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**习题 24.5 解。** 令 $C=A^{-1/2}BA^{-1/2}$。两边具体写成
$$
(A\#_tB)^{-1}=A^{-1/2}C^{-t}A^{-1/2},\qquad
A^{-1}\#_t B^{-1}=A^{-1/2}(A^{1/2}B^{-1}A^{1/2})^t A^{-1/2}.
$$
中间矩阵 $A^{1/2}B^{-1}A^{1/2}$ 正好等于 $C^{-1}$，所以两式相同。行列式则由谱幂计算：
$$
\det(A\#_t B)=\det A\,(\det C)^t
=(\det A)^{1-t}(\det B)^t.
$$
相同的行列式只保证路径保持行列式，不保证保持矩阵。例如 $A=I_2,B=\operatorname{diag}(4,1/4)$，则整条路径为 $\operatorname{diag}(4^t,4^{-t})$，各点行列式都为一，矩阵却不断变化。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 第一组降序前缀和为 $4,8,10,10$，第二组为 $6,8,10,10$，所以第一组被第二组优序。将第二组的 $6,2$ 以 $\theta=1/2$ 混成 $4,4$，恰得到第一组。后一对等总和为 $8$；第一组最大项 $4<5$，而最大两项和 $8>7$，故两个方向各失败一次，它们不可比。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 三行和、三列和都为一，且条目非负。在主对角三项中最小为 $1/2$，故先减去 $(1/2)P_{(1,2,3)}$。余矩阵第一行只有 $(1,2)$ 上的 $1/2$，可分别配上 $(2,1),(3,3)$ 和 $(2,3),(3,1)$ 上的 $1/4$。所以
$$
D=\tfrac12P_{(1,2,3)}+\tfrac14P_{(2,1,3)}+\tfrac14P_{(2,3,1)}.
$$
把三份置换支撑逐条相加便恢复所有条目；三个权之和为一。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 总和都为 $8$，且 $4\le7,\,6\le10,\,7\le11$，所以可以用构造。先在 $7,3$ 上取 $\theta=3/4$，得到 $4,6$，把 $4$ 留在第一位。余向量 $6,1,-3$ 的前两项以 $\theta=4/5$ 混成 $2,5$，固定 $2$ 到第二位。最后将 $5,-3$ 以 $\theta=1/2$ 变为 $1,1$。这三次混合都只动尚未固定的坐标。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 取 $x=(5,2,1)$、$y=(4,4,0)$。两者和为 $8$，平方和分别为 $30,32$，但 $L_1(x)=5>4=L_1(y)$，故 $x\not\preceq_{\mathrm{maj}}y$。令 $t=4$，折线和在 $x$ 上等于 $1$，在 $y$ 上等于 $0$，正好检出该失败。一个凸函数的比较并不能代替题中所有折线阈值的比较。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 优序等价于 $x=\sum_a\theta_a P_a y$，其中各 $\theta_a\ge0$ 且和为一，$P_a$ 为排列矩阵。由凸性 $F(x)\le\sum_a\theta_a F(P_a y)=F(y)$，最后一步用坐标重排不变。极差 $x\mapsto\max_i x_i-\min_j x_j=\max_{i,j}(x_i-x_j)$ 是有限个线性函数的最大值，故凸且重排不变。因此在优序比较下，$x$ 的极差不超过 $y$ 的极差。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** 第一项可取闭区间 $[1,5]$：总和须为 $6$，两项均不超 $5$，等同于第一项落在此区间；二维优序也只有这个条件。若对角均为 $3$，矩阵为 $\begin{pmatrix}3&u\\u&3\end{pmatrix}$，特征值是 $3+u,3-u$，所以 $u=\pm2$，两值均实现。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** 从 $A=\operatorname{diag}(4,1,-1)$ 开始，取 $v=(1/\sqrt3,\sqrt{2/3},0)$、$w=(-\sqrt{2/3},1/\sqrt3,0)$。有 $v^{\mathsf T}Av=2$，$w^{\mathsf T}Aw=3$，$v^{\mathsf T}Aw=-\sqrt2$。余空间取 $b_2=(w+e_3)/\sqrt2,b_3=(w-e_3)/\sqrt2$；它们都是把压缩特征值 $3,-1$ 平均，得到对角 $1,1$。三基向量正交，且 $b_2^{\mathsf T}Ab_3=2$、$v^{\mathsf T}Ab_2=v^{\mathsf T}Ab_3=-1$，所以所求的一张矩阵是
$$
\begin{pmatrix}2&-1&-1\\-1&1&2\\-1&2&1\end{pmatrix}.
$$
它是 $A$ 的正交换基，所以谱未改。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 两组总和都为 $6$，且 $0\le d_i\le4$。首先比较最大项，$3\le4$；但比较最大的两项时，$3+3=6>4+1=5$。所以 $d$ 没有被候选谱优序，由 Schur–Horn 必要性即不可能实现。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 对秩二，阈值为 $t=2$，最大迹为 $6$。等号条件要求值域包含 $e_1$，其余一维在 $\operatorname{span}(e_2,e_3)$ 内。于是全部极大投影都可写为 $e_1e_1^{\mathsf T}+vv^{\mathsf T}$，其中 $v$ 是该二维空间的任意单位向量；取 $v=(e_2+e_3)/\sqrt2$ 就不是从坐标轴中挑出。秩一的阈值为 $4$，相应特征空间仅 $\operatorname{span}(e_1)$，最大迹是 $4$ 且只由投影 $e_1e_1^{\mathsf T}$ 取得。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** 取 $v_1=\sqrt{2/3}(1,0)^{\mathsf T}$、$v_2=\sqrt{2/3}(-1/2,\sqrt3/2)^{\mathsf T}$、$v_3=\sqrt{2/3}(-1/2,-\sqrt3/2)^{\mathsf T}$。两份非水平外积的非对角项相消；两对角系数分别是 $(2/3)(1+1/4+1/4)=1$ 与 $(2/3)(0+3/4+3/4)=1$，所以外积和为 $I_2$。对应投影的 $(i,j)$ 项为 $\langle v_i,v_j\rangle$：对角 $2/3$，非对角 $-1/3$。它也等于 $I_3-\mathbf1\mathbf1^{\mathsf T}/3$，是正交投到坐标和为零的平面。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1。** 以给出的单位向量分别作基，交叉矩阵为 $\operatorname{diag}(3/5,5/13)$，所以这就是按从大到小排的两个余弦，对应正弦为 $4/5,12/13$。式 (27.3) 给出算子范数 $12/13$，以及平方 Frobenius 范数 $2(16/25+144/169)$。具体地 $w_1=e_3,w_2=e_4$，投影差分别在两块给 $\pm 4/5,\pm12/13$，也核对了这两个范数。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2。** 唯一交叉奇异值为 $\sqrt3/2$，角为 $\pi/6$。共享的二维块中投影差确有特征值 $\pm1/2$，但是 $e_3$ 完全在 $V$ 中且垂直 $U$，所以 $(P_U-P_V)e_3=-e_3$，范数达到至少一。上界一可由 (27.3) 看出，也可用 $-I\le -P_V\le P_U-P_V\le P_U\le I$。因此额外的维数产生了比主角更大的间隙。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3。** 设 $a$ 为余弦一的重数、$b$ 为余弦零的重数。二维块 $c_i<1$ 中两条投影轴不同，故没有交集；公共直线各贡献一，得 $\dim(U\cap V)=a$。由 $P_Vu_i=c_i v_i$ 和 $v_i$ 正交知 $U$ 内投影为零的恰是 $b$ 个余弦零方向的张成空间，第二个维数为 $b$。对 $P_U|_V$ 用 $P_Uv_i=c_iu_i$ 与所有未配对 $v_j$ 的零像，得到第三个维数 $b+\ell-k$。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4。** 有公共轴 $e_1$，一个基为 $(e_2,e_3)$、余弦 $3/5$ 的二维块，以及公共正交补 $\mathbb R e_4$。投影差分别给零、正负 $4/5$、再一个零，谱为 $\{0,0,4/5,-4/5\}$。在二维块上 $P_UP_V$ 是 $\begin{pmatrix}9/25&12/25\\0&0\end{pmatrix}$，非零特征值 $9/25$、非零奇异值 $\sqrt{(9/25)^2+(12/25)^2}=3/5$；在公共线上各添一个一。二者不相同，因为矩阵乘积通常不对称。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5。** 令 $M=(I+T^{\mathsf T}T)^{-1/2}$。$x\mapsto(Mx,TMx)$ 是从 $E$ 到 $V$ 的等距满映射，因为 $M(I+T^{\mathsf T}T)M=I$，且 $M$ 可逆。与 $U$ 的标准框作交叉内积给 $M$ 本身；其特征值是 $(1+\sigma^2)^{-1/2}$，其中 $\sigma$ 为 $T$ 的各奇异值。于是每个角有 $\tan\theta=\sigma$，包括补进的零；若奇异值习惯从大到小排，角按从小到大排时要倒过来。两空间同维，故最大正弦给 $\|P_U-P_V\|=\|T\|/\sqrt{1+\|T\|^2}$。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1。** 令两单位向量为 $u,v$，翻转符号使 $\langle u,v\rangle=c=1/2$。$Av=cu$、$Au=c^2u$，所以 $A^m v=c^{2m-1}u$ 而 $A^m u=c^{2m}u$。其范数分别为 $2^{-(2m-1)}$、$2^{-2m}$。交集仅零，第一列初值确达到一般初值的 (28.1) 上界。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2。** 若 $U\subseteq V$，则 $P_VP_U=P_U$，因为 $P_U$ 的像已在 $V$；转置给 $P_U P_V=P_U$. 若 $V\subseteq U$，交换两者同理得两个乘积都是 $P_V$. 所有配对方向的余弦为一（若一者为零空间则没有配对角），所以 $\rho=0$，第一轮之后误差为零。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3。** 写 $v=(e_1+\sqrt3e_2)/2$。两方向张成 $e_1,e_2$ 平面，永久垂直的差是 $e_3$，故最近对为 $(0,e_3)$，距离一。两线方向无公共非零向量，故最近对唯一。从 $te_1$ 投到第二线得 $e_3+(t/2)v$，再投回第一线为 $(t/4)e_1$。故 $x_m=2\cdot4^{-m}e_1$，中间投影为 $e_3+4^{-m}v$，趋到各自最近点。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4。** 在 $U$ 上普通往返的两个倍率为 $\cos^2(\pi/6)=3/4$、$\cos^2(\pi/3)=1/4$，故收缩率 $3/4$。取 $D$ 的最小最大特征值 $1/4,3/4$，式 (28.3) 给 $\omega_*=2$、$q_*=1/2$。带符号的两倍率是 $1-2(1/4)=1/2$、$1-2(3/4)=-1/2$；第二方向改变符号，但范数收缩。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5。** 唯一非公共主角为 $\theta\in(0,\pi/2]$；在该方向的误差因子 $1-\omega\sin^2\theta$ 取零，当且仅当 $\omega=1/\sin^2\theta$。$\theta=\pi/2$ 时等于一，$0<\theta<\pi/4$ 时大于二。这里的算子为 $I-\omega(I-P_U P_V)$ 在 $U$ 上的限制，不是给单个投影乘以 $\omega$，而是组合初始向量与整轮投影后的向量，两个系数的和为一。即使组合系数可小于零，净倍率仍可为零，所以不违反任何单个投影的范数结论。

</div>

## 第二十九章　弦图、Gram 拼接与半正定补全

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

沿中间向量 $x_2$ 正交分解，$x_1=(3/5)x_2+y_1,\ x_3=(4/5)x_2+y_3$，其中 $\|y_1\|=4/5,\ \|y_3\|=3/5$。故 $b_{13}=12/25+\langle y_1,y_3\rangle$，允许区间是 $[0,24/25]$。区间内任一值都可以改变两个残向量的夹角取得。两个端点对应残向量平行或反平行，故总秩为二；严格内点对应残向量线性无关，加上 $x_2$ 后秩为三。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

因为 $\|x_1-x_2\|^2=0$，两向量相同，共享块 $\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)$ 只有秩一，普通逆不存在。沿这个共同方向分解 $x_3=(1/2)x_1+y_3$、$x_4=-(1/2)x_1+y_4$，残长都为 $\sqrt3/2$。所以 $b_{34}=-1/4+\langle y_3,y_4\rangle$ 取遍 $[-1,1/2]$。两个端点只需同一条残方向，可得秩二；任何一组三角数据本身已为秩二，故不能再降。用引理 29.2 时，两个新列都落在共享块的像中，伪逆恰做同样的分解。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

沿三条正边，每对单位向量距离平方为 $2-2(9/10)=1/5$。沿负边，两端距离平方为 $2+2(9/10)=19/5$。若能补成 Gram 矩阵，三角不等式要求 $\sqrt{19/5}\le3/\sqrt5$，平方后却是 $19/5\le9/5$，矛盾。每个边块本身都是正定的，所以不能把局部检查失败当成这个矛盾的原因。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

在 $1,2,3$ 三角形中沿 $x_2$ 分解，两个投影系数同为 $t$，残长为 $\sqrt{1-t^2}$，所以 $b_{13}\in[t^2-(1-t^2),t^2+(1-t^2)]=[2t^2-1,1]$。在 $1,4,3$ 中沿 $x_4$ 分解，两个投影系数分别为 $-t,t$，给区间 $[-1,1-2t^2]$。若 $t>1/\sqrt2$，第一份下界为正，第二份上界为负，两个条目区间无交。因此添加弦不代表随便填一个值就能让两边的团都半正定。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

选根并令根的符号为一。每当父顶点符号 $\varepsilon_u$ 已定，就设子顶点 $\varepsilon_v=\varepsilon_u\operatorname{sgn}(b_{uv})$，沿树递归。每个子顶点只有唯一父顶点，所以同一个符号不会被两条不同路径要求成不同值。令 $x_v=\varepsilon_v\sqrt{d_v}\in\mathbb R$；则 $x_v^2=d_v$ 且边上 $x_u x_v=b_{uv}$。全部条目取一维内积就是所求半正定补全，有正对角故秩恰为一。

</div>

## 第三十章　最大行列式补全与逆矩阵的零

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

树的路径公式给未知项 $X_{13}=(3/5)(4/5)=12/25$，而行列式是 $(1-9/25)(1-16/25)=144/625$。逆矩阵的 $(1,3)$ 条目是第 $(3,1)$ 余子式除以行列式；两行两列的子块为 $\left(\begin{smallmatrix}3/5&12/25\\1&4/5\end{smallmatrix}\right)$，余子式恰为零，与最优性条件吻合。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

路径乘积给 $(X_\star)_{14}=(1/2)(-1/3)(2/5)=-1/15$。行列式为 $(3/4)(8/9)(21/25)=14/25$。第二顶点连两条边，所以逆的第二对角是 $1+(1/4)/(3/4)+(1/9)/(8/9)=35/24$；逆的 $(2,3)$ 条目是 $-(-1/3)/(1-1/9)=3/8$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

共享块 $B=\left(\begin{smallmatrix}1&1/2\\1/2&1\end{smallmatrix}\right)$ 的逆是 $\left(\begin{smallmatrix}4/3&-2/3\\-2/3&4/3\end{smallmatrix}\right)$。用 $b=(1/2,0)^{\mathsf T}$、$c=(0,1/2)^{\mathsf T}$，两次接回的余量皆为 $1-b^{\mathsf T}B^{-1}b=1-c^{\mathsf T}B^{-1}c=2/3$。未知条目为 $b^{\mathsf T}B^{-1}c=-1/6$，行列式为 $\det B\,(2/3)^2=(3/4)(4/9)=1/3$。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

取两个分支各自唯一的最大行列式补全 $X_1,X_2$，并成块对角 $X_1\oplus X_2$，仍是正定可行的。它的逆为 $X_1^{-1}\oplus X_2^{-1}$，在跨分支位置自然是零，在各内部自由位置也由最优性而为零。因此符合定理 30.1 的逆零条件；它就是整矩阵唯一的最优补全。行列式等于两个各自最优行列式的乘积。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

先把两个弦填零，所得循环矩阵的特征值是 $1+2r,1-2r,1,1$，其中 $r=1/4$，所以至少有一个正定补全。四环旋转保持指定数据，唯一最优补全也旋转不变，故两条弦均等于某个 $x$。四个特征值是 $1+2r+x,1-2r+x,1-x,1-x$；行列式为 $(1-x)^2((1+x)^2-4r^2)$。正定可行区间为 $-1/2<x<1$，在其内部将对数导数置零，得到 $x^2+x=2r^2=1/8$。符合区间的根是 $x=(\sqrt{3/2}-1)/2$，另一个根不在可行区间。非弦图并非每份数据都不能补，上一章只否定对所有局部正定数据的统一保证，所以不矛盾。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 对单位向量 $(u,w)$，其二次型值为 $|u|^2+4|w|^2=1+3|w|^2$。由于 $|w|^2$ 可取 $[0,1]$ 中任一值，$W(A)=[1,4]$。求特征值时要求 $Ax=\lambda x$，本例非零的特征向量只能在一个坐标轴上，给 $1$ 或 $4$；求数值域只是计算 $x^*Ax$，不要求 $Ax$ 平行于 $x$，因此能混合获得整个区间。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** 中心为零，焦点 $\pm1$。由 (31.2)，沿实轴的长半轴为 $\sqrt2$，沿虚轴的短半轴为 $1$。独立地，
$$
 H_\theta=
 \begin{pmatrix}
 \cos\theta & e^{-i\theta}\\
 e^{i\theta} &-\cos\theta
 \end{pmatrix}
$$
迹为零、行列式为 $-(1+\cos^2\theta)$，所以最大特征值 $\sqrt{1+\cos^2\theta}$ 即支持函数。以坐标 $(\sqrt2 u,v)$ 参数化椭圆盘，$u^2+v^2\le1$，在方向 $(\cos\theta,\sin\theta)$ 上取最大也得 $\sqrt{2\cos^2\theta+\sin^2\theta}=\sqrt{1+\cos^2\theta}$，与独立计算吻合。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** 对单位向量 $(u,w)$，$x^*Ax=2\overline u w$，故模至多 $|u|^2+|w|^2=1$。反过来任给 $\rho e^{i\varphi}$，$0\le\rho\le1$，取 $s\in[0,\pi/4]$ 使 $\sin(2s)=\rho$，并置 $u=\cos s$、$w=e^{i\varphi}\sin s$。则 $x$ 是单位向量，且 $x^*Ax= e^{i\varphi}\sin(2s)=\rho e^{i\varphi}$。所以在单位圆周内任意半径都能达到，中心也在内。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 对每个单位向量，$x^*A^*x=\overline{x^*Ax}$，取遍即得逐点共轭。对分块单位向量 $(x,y)$，写 $s=\|x\|_2^2$，则 $\|y\|_2^2=1-s$。若 $0<s<1$，二次型值为
$$
 s(x/\sqrt s)^*A(x/\sqrt s)
 +(1-s)(y/\sqrt{1-s})^*B(y/\sqrt{1-s}).
$$
所以属于两个数值域间的凸组合；若 $s=0$ 或 $1$，只剩一个值，不做任何除零。反向给定两个单位向量 $u,v$ 和 $s\in[0,1]$，用 $(\sqrt s\,u,\sqrt{1-s}\,v)$ 即可实现对应组合。由两个数值域本身已凸，任意较长的凸组合可分别将两侧项合并，得到恰为 $\operatorname{conv}(W(A)\cup W(B))$。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 角 $\pi/2$ 所最大化的是虚部，$H_{\pi/2}=\operatorname{diag}(0,0,1)$。简单最大特征值 $1$ 迫使单位向量只在第三坐标，取等值恰为 $i$。角 $-\pi/2$ 所最大化的是负虚部，$H_{-\pi/2}=\operatorname{diag}(0,0,-1)$。最大特征值 $0$ 的特征子空间是前两个坐标；它上面的 $x^*Ax=-|x_1|^2+|x_2|^2$ 正好遍历 $[-1,1]$，这就是完整的支持线段。一般有重数时还需看原二次型在最大子空间是否变化；本例中确实变化。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** 对角逆矩阵的两个对角元为 $(is+1)^{-1},(is-1)^{-1}$，其模相等，故
$$
 \|(isI-A)^{-1}\|_2=\frac1{\sqrt{1+s^2}} .
$$
但 $W(A)=[-1,1]$，$is$ 到该线段的距离为 $s$，(32.3) 给 $1/s$。当 $s$ 趋零，精确模趋于 $1$ 而上界趋于无穷。这里近的是数值域的一段内部，不是特征值；正规矩阵的谱信息仍是更精确的预解描述。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** 变参数公式给
$$
 x(t)=e^{tA}x(0)+\int_0^t e^{(t-s)A} f(s)\,ds .
$$
首项的范数至多 $e^{-\alpha t}\|x(0)\|_2$；由 (32.2)，被积项的范数至多 $e^{-\alpha(t-s)}F$。积分即得
$$
 \|x(t)\|_2\le e^{-\alpha t}\|x(0)\|_2
             +\frac{F}{\alpha}(1-e^{-\alpha t}).
$$
若输入为零，得到指数衰减；若持续有界，长期上界不超过 $F/\alpha$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** 对 $\kappa=3$，(32.4) 的对数导数在 $\sqrt{4+9t^2}=3$ 时恰为零，因而 $t_*=\sqrt5/3$；此前为正，此后为负。代入 (32.4) 得最大倍数
$$
 \frac{3+\sqrt5}{2}\exp(-\sqrt5/3).
$$
它大于 $1$，因为从 $t=0$ 起对数导数为 $-1+3/2=1/2>0$，并持续为正到 $t_*$。此处两个特征值虽都是 $-1$，指数中还有随 $t$ 增大的非零幂零项；该项能暂时盖过衰减，最终才被 $e^{-t}$ 压下。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 由 (32.5)，$\kappa=0$ 时半径为 $1/4$；$\kappa=2$ 时半径为 $\sqrt{(1/4)(2+1/4)}=3/4$。给定点到圆心的距离是 $1/2$，故只在第二个伪谱中。独立检验：在第一例 $s_{\min}=1/2$，大于 $1/4$；在第二例
$$
 s_{\min}=\frac{\sqrt{4+4(1/2)^2}-2}{2}
         =\frac{\sqrt5-2}{2}<\frac14 .
$$
因此命题 32.3 说明后者确有秩至多一且范数小于 $1/4$ 的扰动使这个点变成特征值，前者做不到。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** 直接算 $D^{-1}ND=N/4$，所以 $B=D^{-1}A_4D=-I+N$，$\mu_2(B)=-1+1/2=-1/2$。因为 $D^{-1}e^{tA_4}x=e^{tB}D^{-1}x$，在加权长度中有 $\|e^{tA_4}x\|_D\le e^{-t/2}\|x\|_D$。原长度则由
$$
 \|e^{tA_4}\|_2\le\|D\|_2\,\|e^{tB}\|_2\,\|D^{-1}\|_2
                  \le4e^{-t/2}
$$
得到一条带因子 $4$ 的上界，两条界量的长度不是同一个，因此不能推出短时间原欧氏长度不增长。事实上 $\mu_2(A_4)=1>0$，原欧氏范数中确有瞬态放大。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

两行和为三与七，由定理 33.3 得 $3\le\rho\le7$，而因不全相等，两边实际上严格。特征多项式为 $(z-2)(z-4)-3=z^2-6z+5=(z-1)(z-5)$，所以 $\rho=5$。解 $(A-5I)v=0$ 得第二分量是第一分量三倍，可取 $v=(1,3)^\mathsf T>0$；确实 $Av=(5,15)^\mathsf T=5v$。此试向量的两个比值都等于五，双侧证书随即收紧为同一点。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

从 $A^\mathsf T w=5w$ 得 $-3w_1+3w_2=0$，故 $w_1=w_2$。与 $v=(1,3)^\mathsf T$ 配对取一要求 $w=(1,1)^\mathsf T/4$。由 (33.5) 得极限
$$
 vw^\mathsf T=\frac14\begin{pmatrix}1&1\\3&3\end{pmatrix}.
$$
另一个特征值为一，归一化后为 $1/5$，且两值不同使两个块都一维；因此误差实际正是 $5^{-k}(I-vw^\mathsf T)$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

行和一给 $P\mathbf1=\mathbf1$，列和一给 $\mathbf1^\mathsf T P=\mathbf1^\mathsf T$。由谱定理 33.2 的结论，正特征值一为谱半径；取右向量 $v=\mathbf1$，左向量 $w=\mathbf1/n$，配对恰为一。因此定理 33.4 给 $P^k\to \mathbf1\mathbf1^\mathsf T/n$，每个元素为 $1/n$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

取 $A=\begin{pmatrix}1&2\\2&1\end{pmatrix}$，每个元素严格为正，但向量 $(1,-1)^\mathsf T$ 的二次型值为负二，所以不正定。特征向量 $(1,1)^\mathsf T,(1,-1)^\mathsf T$ 的对应特征值分别为三、负一。谱半径三单重、主向量严格正，其他特征值绝对值一严格小于三。这正符合正元素矩阵的 Perron 结论，却与正定矩阵的全部特征值为正的要求不同。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

取严格正左 Perron 向量 $w$。向量 $2x-Ax$ 非负而至少一个分量为正，故 $w^\mathsf T(2x-Ax)>0$。由于 $w^\mathsf TA=\rho w^\mathsf T$，这等于 $(2-\rho)w^\mathsf T x>0$，后因子正，故 $\rho<2$。反向假设时同样取 $w^\mathsf T(Ax-2x)>0$ 得 $\rho>2$。严格性依赖正左特征向量，而不仅是逐项的非负比较。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

两个顶点之间各有一条反向的边，没有自环，所以图强连通且所有闭游走长度为二的倍数，二本身可以达到，周期二。$A^2=6I$，特征值由多项式 $z^2-6$ 得 $\pm\sqrt6$，谱半径 $\rho=\sqrt6$。归一化后有 $(A/\rho)^{2k}=I$、$(A/\rho)^{2k+1}=A/\rho$，故两子列极限分别为 $I$ 与 $\begin{pmatrix}0&2/\sqrt6\\3/\sqrt6&0\end{pmatrix}$，整个序列不收敛。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

存在双向边且顶点一有自环，故不可约且闭游走长度最大公约数为一。$A^2=\begin{pmatrix}7&2\\3&6\end{pmatrix}$ 所有元素严格为正，确为本原矩阵。特征多项式 $z^2-z-6=(z-3)(z+2)$，所以谱半径三且另一个特征值负二的模严格更小，与周期一的外围谱结论一致。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

图为三个顶点的有向循环，所以不可约、周期三。$A^3=24I$，直接展开特征多项式为 $z^3-24$，根为 $\rho,\rho e^{2\pi i/3},\rho e^{4\pi i/3}$，其中 $\rho=24^{1/3}$。归一化矩阵 $A/\rho$ 的三次幂为恒等，所以余数为零、一、二的各子列恒为 $I,A/\rho,A^2/\rho^2$，其中
$$
 A^2=\begin{pmatrix}0&0&6\\12&0&0\\0&8&0\end{pmatrix}.
$$
因此子列极限就是这三个矩阵。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

以类一 $\{1,2\}$ 与类二 $\{3,4\}$ 为块，令 $B=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix}$，$P=\begin{pmatrix}0&B\\B&0\end{pmatrix}$，零处都是二阶零块。每行和一；双向跨类均可达且存在两步返回，无奇数长度闭游走，故周期二。因为 $B^2=B$，对所有 $k\ge1$ 有 $P^{2k}=\operatorname{diag}(B,B)$，对所有 $k\ge0$ 有 $P^{2k+1}=P$。平稳向量为 $(1,1,1,1)^\mathsf T/4$（矩阵列和也为一），故 (34.4) 的允许目标类中每元素极限 $2/4=1/2$，恰为这些矩阵；其他目标类均为零。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

取 $\operatorname{diag}(2,1)$，两个不同顶点互不可达，所以不是不可约。谱半径二，若 $(2x_1,x_2)^\mathsf T=2(x_1,x_2)^\mathsf T$，即 $x_2=0$，不可能有严格正右 Perron 向量。另取 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$，图双向强连通，所以不可约；两步恰回到原点，周期二，偶次幂为恒等矩阵、奇次幂为原矩阵，从未出现严格正幂。因此不可约保证可沿某些长度连接所有顶点，本原还要求同一足够长长度可同时连接全部顶点对。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解。** 设任意二维子空间为 $L$，取 $H=\operatorname{span}(e_1,e_2,e_3)$，其维数为三，于是 $\dim(L\cap H)\ge2+3-4=1$。交集中任一单位向量 $x$ 满足
$$
 x^{\mathsf T}Ax=-3x_1^2-x_2^2+4x_3^2\le4,
$$
因此 $m_A(L)\le4$，这里的 $L$ 未作任何关于坐标方向的限制。取 $L=\operatorname{span}(e_3,e_4)$，则每个单位向量有 $x^{\mathsf T}Ax=4x_3^2+8x_4^2\ge4$，且在 $e_3$ 处取等。故所求最大最小商恰为四。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解。** 记 $u=(e_1+e_4)/\sqrt2$，$v=(e_2+e_3)/\sqrt2$；它们正交且均为单位向量。二者的支持坐标互不相交，故 $\langle u,Av\rangle=0$。对角元分别是 $u^{\mathsf T}Au=(0+8)/2=4$、$v^{\mathsf T}Av=(2+4)/2=3$。所以在 $(u,v)$ 基下，压缩矩阵为
$$
       \begin{pmatrix}4&0\\0&3\end{pmatrix},
$$
其有序特征值为 $(3,4)$。由于 $n-m=2$，所需区间为 $0\le\mu_1\le4$，$2\le\mu_2\le8$，二者都满足。另一方面 $Au=8e_4/\sqrt2$。$U$ 内向量的第一、四坐标总是相等，而 $Au$ 的这两个坐标一零一非零，故 $Au\notin U$，从而 $U$ 不是不变子空间。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解。** Weyl 下界的指标须满足 $i+j-1=2$，因此只有 $(i,j)=(1,2),(2,1)$。两者分别给出 $0+2=2$、$3-5=-2$，取较强者得 $\lambda_2(A+B)\ge2$。上界指标须满足 $i+j-3=2$，故 $(i,j)=(2,3),(3,2)$，分别给出 $3+7=10$ 与 $9+2=11$。取较小者得 $\lambda_2(A+B)\le10$，所以用 (35.3) 中对应指标的最强区间为
$$
                  2\le\lambda_2(A+B)\le10.
$$
其他指标也可以借助有序谱的单调性为中间值提供界，但此例中关于最小值的下界只有 $-5$，关于最大值的上界只有 $16$，并不改进上述区间。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解。** 记 $E=B-A$。半正定条件即对每个 $x$ 有 $x^{\mathsf T}Ex\ge0$，故在任意非零子空间 $L$ 上，$M_B(L)\ge M_A(L)$。对所有 $k$ 维子空间取最小值并使用 (35.1)，即 $\lambda_k(B)\ge\lambda_k(A)$。若 $E$ 正定，由有限维实对称谱定理及正定性的定义可知其最小特征值 $c=\lambda_1(E)>0$。因而对每个单位向量 $R_B(x)\ge R_A(x)+c$，所以 $M_B(L)\ge M_A(L)+c$，再取最小值得到 $\lambda_k(B)\ge\lambda_k(A)+c>\lambda_k(A)$。严格性来自统一的正下界，而非仅仅对每个向量有个别正差。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解。** 新矩阵为 $\operatorname{diag}(M,1,2,3)$，因为 $M>3$，有序谱是 $(1,2,3,M)$。$E$ 半正定且秩为一，由 (35.5) 及半正定单调性，应有 $\lambda_k(A)\le\lambda_k(A+E)\le\lambda_{k+1}(A)$ 对 $k=1,2,3$ 成立。这里依次为 $0\le1\le1,\ 1\le2\le2,\ 2\le3\le3$，上界全都达到。对 $k=4$，只有 $M\ge3$ 的下界，原谱的第五项并不存在。由于可以取 $M$ 任意大，仅凭秩一和半正定绝不可能推出最后一项仍不超过三。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解。** $p(t)=t(t-2)(t-4)$，$q(t)=(t-1)(t-3)$。原谱互异且目标严格交错。分别计算比值得
$$
 w_1=\frac{(-1)(-3)}{(-2)(-4)}=\frac38,\quad
 w_2=\frac{1\cdot(-1)}{2\cdot(-2)}=\frac14,\quad
 w_3=\frac{3\cdot1}{4\cdot2}=\frac38.
$$
三者为正且和为一，取 $v_i=\sqrt{w_i}$ 可得单位向量。代入 (36.1)：
$$
 \begin{aligned}
 p_U(t)&=\tfrac38(t-2)(t-4)+\tfrac14t(t-4)+\tfrac38t(t-2)\\
       &=t^2-4t+3=(t-1)(t-3).
 \end{aligned}
$$
因此压缩谱恰为一、三。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解。** 若 $v$ 为单位向量，令 $a=v_1^2+v_2^2$，则 $v_3^2=1-a$。按 (36.1)，重复零特征值的两个余因子同为 $t(t-6)$，另一个为 $t^2$。故
$$
        p_U(t)=at(t-6)+(1-a)t^2=t(t-6a).
$$
要使其等于 $t(t-4)$，必要且充分条件是 $a=2/3$，即 $v_1^2+v_2^2=2/3,\ v_3^2=1/3$。例如 $(\sqrt{2/3},0,1/\sqrt3)$ 与 $(0,\sqrt{2/3},1/\sqrt3)$ 都满足条件，且两者既不相等也不相反，故给出两个不同超平面。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解。** $n=4,m=2,r=2$，所需条件为 $0\le1\le4$ 与 $2\le5\le6$，因此可以实现。由 (36.6)，中间谱为
$$
 (\nu_1,\nu_2,\nu_3)
   =(0,\max\{2,1\},\max\{4,5\})=(0,2,5).
$$
它与原谱交错：$0\le0\le2,\ 2\le2\le4,\ 4\le5\le6$。目标谱与中间谱也交错：$0\le1\le2,\ 2\le5\le5$。因此两次应用定理36.4：先找到相应三维超平面，再在其中找二维超平面。后者压缩前者所得矩阵，等同于直接压缩原矩阵，因为嵌套子空间的投影满足 $P_VP_W=P_V$。这给出需要的二维压缩。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解。** 由 (36.1)，在 $t=\lambda_i$ 处代入，除 $v_i^2p_i(\lambda_i)$ 外其他各项都为零。由于谱互异，$p_i(\lambda_i)\ne0$，所以
$$
                 v_i^2=\frac{q(\lambda_i)}{p_i(\lambda_i)} .
$$
因此每一个坐标平方唯一确定。若严格交错，则这些平方全为正，由命题36.2任意为各坐标选择正、负的平方根都得到相同的压缩多项式，且给出单位向量。一共有 $2^n$ 个这样的单位向量，两单位法向量确定同一超平面的充要条件是它们相等或相反（因为该超平面的正交补恰为一维）。故不同超平面精确有 $2^{n-1}$ 个。这里固定的是原矩阵的一组正交归一特征基，换基不改变实际超平面集合。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解。** 当 $r=2$ 时，两个目标值的允许区间分别为 $[1,5]$ 与 $[2,8]$，并要求非降序。$(0,6)$ 的第一项低于一，不可实现；$(6,7)$ 的第一项大于五，也不可实现。$(2,6)$ 与 $(4,4)$ 均满足区间条件，所以定理36.5 保证存在。按 (36.6)，对 $(2,6)$ 取
$$
  \nu=(1,\max\{2,2\},\max\{5,6\})=(1,2,6);
$$
其满足 $1\le1\le2,\ 2\le2\le5,\ 5\le6\le8$，目标值满足 $1\le2\le2,\ 2\le6\le6$。对 $(4,4)$，取
$$
  \nu=(1,\max\{2,4\},\max\{5,4\})=(1,4,5),
$$
对应两层交错为 $1\le1\le2,\ 2\le4\le5,\ 5\le5\le8$ 和 $1\le4\le4,\ 4\le4\le5$。虽有重复目标值，弱交错定理仍然适用，所以两者均可通过嵌套超平面实现。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** 取 $A=\begin{pmatrix}2&1\\1&3\end{pmatrix},B=(0,2)^\mathsf T,C=B^\mathsf T,D=(4)$。$\det A=5$，且
$$
A^{-1}B=\frac15\begin{pmatrix}3&-1\\-1&2\end{pmatrix}\binom02
=\binom{-2/5}{4/5}.
$$
故 $CA^{-1}B=8/5$，Schur 补为 $S=4-8/5=12/5$。由命题 37.1，$\det M=5\cdot12/5=12$，而两块 $A,S$ 均可逆，故 $\operatorname{rank}M=2+1=3$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 取 $A=2,B=1,C=3,D=4$，补为 $S=5/2$，第二块方程化为
$$
\frac52y=10-3\cdot\frac52=\frac52 .
$$
所以 $y=1$，由第一块方程恢复 $x=(5-y)/2=2$。代回原两方程分别有 $2x+y=4+1=5$、$3x+4y=6+4=10$，均满足。$S$ 非零也表明这个小系统及原系统的解均唯一。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** $A=-2$ 可逆，补为
$$
S=3-1\cdot(-1/2)\cdot1=7/2>0 .
$$
于是 $A$ 的惯性为 $(0,1,0)$，$S$ 的为 $(1,0,0)$；由命题 37.4，$H$ 的惯性为 $(1,1,0)$。固定第二变量 $y$，二次型 $-2x^2+2xy+3y^2$ 在 $|x|\to\infty$ 时趋于负无穷。虽然按消元得到的临界点 $x=y/2$ 确实存在，它对应的是关于 $x$ 的最大值而非最小值。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** $A^\dagger=\operatorname{diag}(1/2,0)$，且 $A^\dagger B=(1,0)^\mathsf T$。$B$ 的值域包含在 $A$ 的值域 $\operatorname{span}(e_1)$ 中，补为 $S_\dagger=3-2=1$，故定理 37.5 给整体半正定、秩为 $1+1=2$。整个矩阵为 $\begin{pmatrix}2&0&2\\0&0&0\\2&0&3\end{pmatrix}$，核恰为 $\operatorname{span}(e_2)$：固定非零的第一、第三坐标组成的子块行列式 $6-4=2$，故不能贡献额外核向量。虽然主块 $A$ 奇异，但合同矩阵是单位块三角矩阵，仍可逆；值域条件保证交叉块被严格消去。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** $A^\dagger B=0$，故形式上的补为 $S_\dagger=3$。然而 $\operatorname{ran}B=\operatorname{span}(e_2)$ 不包含于 $\operatorname{ran}A=\operatorname{span}(e_1)$，定理 37.5 的第二项失败。具体固定 $y=1$ 并取第一组变量 $x=(0,t)^\mathsf T$，二次型为 $x^\mathsf T A x+2x^\mathsf T B+D=2t+3$，当 $t\to-\infty$ 时无下界，所以矩阵不是半正定。这说明仅计算伪逆补而不核对值域，会把一个甚至无法作有限最小化的二次型误判为半正定。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** $VU=2\cdot1+0\cdot2+1\cdot3=5$，故 Sylvester 恒等式给 $\det(I_3+UV)=1+5=6$。直接计算
$$
I_3+UV=\begin{pmatrix}3&0&1\\4&1&2\\6&0&4\end{pmatrix}.
$$
按第二列展开，唯一非零项是中间的 $1$，所以行列式为 $3\cdot4-1\cdot6=6$，与小矩阵的标量行列式完全一致。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** $A^{-1}u=(1/2,1/3)^\mathsf T$，$s=1+1/2+1/3=11/6$。代入秩一公式得
$$
(A+uv^\mathsf T)^{-1}
=\begin{pmatrix}1/2&0\\0&1/3\end{pmatrix}
-\frac6{11}\begin{pmatrix}1/4&1/6\\1/6&1/9\end{pmatrix}
=\frac1{11}\begin{pmatrix}4&-1\\-1&3\end{pmatrix}.
$$
更新矩阵为 $\begin{pmatrix}3&1\\1&4\end{pmatrix}$，与右边乘积为 $\frac1{11}\begin{pmatrix}11&0\\0&11\end{pmatrix}=I_2$，验证正确。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** $s=1+v^\mathsf T u=1-1=0$。对 $b=(0,2)^\mathsf T$，$v^\mathsf Tb=0$，所以小系统是 $0\cdot y=0$，任取 $y\in\mathbb R$。恢复得 $x=b-uy=(-y,2)^\mathsf T$，即全部解 $(t,2)^\mathsf T$，$t\in\mathbb R$。对 $b=(1,2)^\mathsf T$，小系统右端 $v^\mathsf Tb=-1$，方程 $0\cdot y=-1$ 无解，因此原系统也无解。直接检查更新矩阵 $\operatorname{diag}(0,1)$ 的方程，结论一致。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** 由 $A=I_3$，
$$
S=I_2+VU=\begin{pmatrix}0&0\\0&1\end{pmatrix}.
$$
所以 $\det(A+UV)=0$，$\operatorname{rank}(A+UV)=3-2+1=2$。小矩阵核为 $\operatorname{span}((1,0)^\mathsf T)$，若取 $y=(t,0)^\mathsf T$，原核向量恢复为 $-Uy=(-t,0,0)^\mathsf T$，构成 $\operatorname{span}(e_1)$。对这个 $x$ 再算 $Vx=(t,0)^\mathsf T=y$，验证互逆。直接相加得全矩阵 $\begin{pmatrix}0&0&1\\0&1&2\\0&0&1\end{pmatrix}$，与秩、核及行列式结论相符。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** 不对 $C$ 取逆，将 $UC=C$ 作为原公式中的左更新因子，右更新因子仍为 $I_2$，故
$$
S=I_2+C=\operatorname{diag}(2,1).
$$
它可逆，代入原公式得到 $I_2-C(I_2+C)^{-1}=\operatorname{diag}(1/2,1)$，正是 $(I_2+C)^{-1}$。若改用中间块形式 $A^{-1}-A^{-1}U(C^{-1}+VA^{-1}U)^{-1}VA^{-1}$，其中 $C^{-1}$ 不存在，不能直接应用。中间块奇异只妨碍这个改写，不妨碍原低秩更新及实际方阵的可逆性。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 直接乘法给
$$
AB=BA=\begin{pmatrix}2&2&0\\2&2&0\\0&0&20\end{pmatrix}.
$$
在依次为 $(e_1+e_2)/\sqrt2,(e_1-e_2)/\sqrt2,e_3$ 的正交单位基中，$A$ 在前两方向均有特征值 $2$，第三方向特征值 $5$；$B$ 在三个方向依次有特征值 $2,0,4$。因此两个对角表示分别为 $\operatorname{diag}(2,2,5)$、$\operatorname{diag}(2,0,4)$。这也直接核实所给基确为共同特征基。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** 在 $A$ 的特征值 $1$ 对应的第一坐标及第二坐标的混合方向上需注意：题设 $A=\operatorname{diag}(1,1,2)$，所以前两个坐标属于同一二维特征空间，$B$ 在其中交换 $e_1,e_2$。它给方向 $e_1+e_2$ 的特征值 $1$ 与 $e_1-e_2$ 的特征值 $-1$；第三个方向 $e_3$ 的特征值为 $3$。因此共同特征值组和空间为
$$
(1,1):\operatorname{span}(e_1+e_2),\qquad
(1,-1):\operatorname{span}(e_1-e_2),\qquad
(2,3):\operatorname{span}(e_3).
$$
单算子谱为 $\{1,2\}$ 和 $\{-1,1,3\}$，其笛卡尔积有六个组合，但只有上面三个交空间非零。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 单算子插值投影给
$$
P_{A,2}=A-I=\operatorname{diag}(0,1,1),\quad
P_{A,1}=2I-A=\operatorname{diag}(1,0,0),
$$
$$
P_{B,3}=4I-B=\operatorname{diag}(1,1,0),\quad
P_{B,4}=B-3I=\operatorname{diag}(0,0,1).
$$
按相同标记乘积，$P_{(2,3)}=(A-I)(4I-B)=\operatorname{diag}(0,1,0)$，像为 $\operatorname{span}(e_2)$；$P_{(1,4)}=(2I-A)(B-3I)=0$，像为零空间。故组合 $(1,4)$ 虽来自两单算子的谱，却不是实际共同特征值组。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 两矩阵均等于各自的转置，故实对称。但
$$
AB=\begin{pmatrix}0&1\\2&0\end{pmatrix},
\qquad BA=\begin{pmatrix}0&2\\1&0\end{pmatrix},
$$
二者不同。若存在共同特征基，两者在该基下均为对角矩阵，因此必交换，与上述计算矛盾。因此不仅没有共同正交单位基，甚至没有任意共同特征基。分别可正交对角化的事实来自实谱定理，并不意味着共同对角化。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 恒等矩阵与所有矩阵交换，且 $N(I+N)=N+N^2=(I+N)N=N$，所以这三者两两交换。它们在标准基分别为恒等、严格上三角和单位上三角矩阵，已共同三角化。$N$ 是非零幂零矩阵，唯一特征值为零，但其核只有一维；若可对角化，就会相似于零对角矩阵，变成零算子，矛盾。故不可能有共同特征基。这个例子满足定理 39.7 的交换条件和结论，但不满足定理 39.3 所要求每个算子可对角化的前提。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** $B^{-1/2}=\operatorname{diag}(1,1/\sqrt3)$，故
$$
H=B^{-1/2}AB^{-1/2}=\operatorname{diag}(2,3).
$$
广义特征值为 $2,3$，相应 $B$-正交单位基为 $x_1=e_1,x_2=e_2/\sqrt3$。直接有 $Ax_1=2Bx_1,Ax_2=3Bx_2$，且 $x_i^\mathsf T Bx_j=\delta_{ij}$。普通特征值是 $A$ 的 $2,9$；第二个普通特征值经 $B$ 的第二方向长度权重 $3$ 调整成广义特征值 $3$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** 以题给 $x_1=(1,-1/2)^\mathsf T/\sqrt2,x_2=(1,1/2)^\mathsf T/\sqrt2$ 直接计算，
$$
Ax_1=(1,-2)^\mathsf T/\sqrt2=Bx_1,\qquad
Ax_2=(3,6)^\mathsf T/\sqrt2=3Bx_2.
$$
两个 $B$-范数平方均为 $(1+4/4)/2=1$，交内积为 $(1-4/4)/2=0$。同时
$$
AB=\begin{pmatrix}2&8\\2&32\end{pmatrix},\qquad
BA=\begin{pmatrix}2&2\\8&32\end{pmatrix},
$$
故不交换，无法共同相似对角化。但以两个广义特征向量作列的 $S$ 仍使 $S^\mathsf TBS=I$ 与 $S^\mathsf TAS=\operatorname{diag}(1,3)$。前者保持算子的相似意义下乘积结构，后者变换的是二次型。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 对 $B_1=I_2$，普通化矩阵为 $\operatorname{diag}(2,9)$，广义谱非降列为 $(2,9)$。对 $B_2$，普通化矩阵为 $\operatorname{diag}(2/2,9/3)=\operatorname{diag}(1,3)$，广义谱为 $(1,3)$。因为 $A\succeq0$ 且 $B_2-B_1=\operatorname{diag}(1,2)\succeq0$，命题后的单调性预言两个同序特征值均不增；这里有 $1\le2,3\le9$，确实满足，且两处均严格减少。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** $B^{-1/2}=\operatorname{diag}(1,1/2)$，所以
$$
H_1=\begin{pmatrix}2&1\\1&2\end{pmatrix},
\qquad H_2=\begin{pmatrix}3&-1\\-1&3\end{pmatrix}.
$$
它们之和为 $5I_2$，故交换。取正交矩阵
$$
Q=\frac1{\sqrt2}\begin{pmatrix}1&1\\-1&1\end{pmatrix},\qquad
S=B^{-1/2}Q=\frac1{\sqrt2}\begin{pmatrix}1&1\\-1/2&1/2\end{pmatrix}.
$$
在 $Q$ 的两列方向上，$H_1$ 的特征值依次为 $1,3$，$H_2$ 的为 $4,2$；于是 $S^\mathsf TBS=I_2$，$S^\mathsf TA_1S=\operatorname{diag}(1,3)$，$S^\mathsf TA_2S=\operatorname{diag}(4,2)$。同一个 $S$ 同时完成三项要求。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** 不定 $B$ 的例子中
$$
\det(A-\lambda B)=\det\begin{pmatrix}-\lambda&1\\1&\lambda\end{pmatrix}
=-\lambda^2-1,
$$
零点为 $\lambda=\pm i$。$B$ 不是正定矩阵，无法取正定可逆平方根并形成真正的 $B$-内积，因而定理 40.1 的 Hermitian 普通化步骤缺失。第二个例子中 $Ax=\lambda Bx$ 的坐标式为 $x_1=\lambda x_1,x_2=0$。非零向量必须有 $x_1\ne0$，故唯一有限广义特征值为 $\lambda=1$，对应特征向量空间 $\operatorname{span}(e_1)$，不可能覆盖整个二维空间。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1** $A^\mathsf T=-A$，在实或复数域上由反对称性得 $v^\mathsf TAv=0$，故定义交替型。求核，第一行与第三行均要求 $x_2=0$，第二行要求 $-2x_1+3x_3=0$，所以根空间为 $\operatorname{span}((3,0,2)^\mathsf T)$，维数一，秩为二。取 $e=e_1,f=e_2/2$（标准坐标向量），则 $\omega(e,f)=a_{12}/2=1$，得到所需非退化二维配对方向。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2** 由 $Jf=(1,0)^\mathsf T$，有 $\omega(e,f)=e^\mathsf TJf=1$。对 $v=(3,4)^\mathsf T$，
$$
\omega(v,f)=3,\qquad \omega(e,v)=e^\mathsf T(4,-3)^\mathsf T=1 .
$$
故配对消元公式给 $v_0=v-3e-f=(0,0)^\mathsf T$。本例的 $H=\operatorname{span}(e,f)$ 已是整个二维空间，所以正交补恰为零空间，$v=3e+f$ 就是所求唯一分解。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3** 任意向量写为 $v=a e_1+b f_1+c e_2+d f_2$。因 $\omega(e_1,v)=b$，条件 $v\in W^\omega$ 等价于 $b=0$，故
$$
W^\omega=\operatorname{span}(e_1,e_2,f_2).
$$
再对这个空间的三个基方向取型值，要求 $b=d=c=0$，得到 $(W^\omega)^\omega=\operatorname{span}(e_1)=W$。子空间 $L=\operatorname{span}(e_1,e_2)$ 含 $W$，其任意两个方向的型值均为零，维数二恰为全空间的一半，故由定理 41.6 是 Lagrangian 子空间。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4** $L$ 中两基向量的型值均零，所以 $L$ 各向同性，且维数等于二，是 Lagrangian；也可直接解条件 $\omega(e_1,v)=\omega(e_2,v)=0$，得到 $L^\omega=L$。而 $H$ 中 $\omega(e_1,f_1)=1$，故它不是各向同性；对向量 $v=a e_1+b f_1+c e_2+d f_2$，要求 $\omega(e_1,v)=b=0$、$\omega(f_1,v)=-a=0$，所以 $H^\omega=\operatorname{span}(e_2,f_2)$。两者虽然维数相同，但限制型在 $L$ 上恒零、在 $H$ 上非退化，因此性质不同。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5** 由于 $g_1=f_1+e_2,g_2=f_2$，有 $\omega(g_1,g_2)=\omega(e_2,f_2)=1$。按修正公式取 $c_{12}=1/2,c_{21}=-1/2,c_{11}=c_{22}=0$，故新补向量为
$$
g'_1=g_1-\tfrac12e_2=f_1+\tfrac12e_2,\qquad
g'_2=g_2+\tfrac12e_1=f_2+\tfrac12e_1.
$$
它们与原 $e_i$ 的配对仍为 $\delta_{ij}$，因为添加的是 $L$ 中向量；并且 $\omega(g'_1,g'_2)=-1/2+1/2=0$，自身型值由交替性为零。所给正好满足补齐辛基的配对条件。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1** 代入四阶展开式，
$$
\operatorname{Pf}(A)=a_{12}a_{34}-a_{13}a_{24}+a_{14}a_{23}
=2\cdot6-(-1)\cdot5+3\cdot4=29 .
$$
因此平方恒等式给 $\det A=29^2=841$。注意中间配对的符号本来为负，但给定的 $a_{13}$ 自身为负，因此该项贡献为正五。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2** 标准块 $J$ 有 $\operatorname{Pf}(J)=1$、$\det J=1$，故块乘法性给 $\operatorname{Pf}(J\oplus J)=1$，行列式也为一。令 $P$ 为交换第一、第二坐标的置换矩阵，则 $\det P=-1$，同时交换行与列正是合同 $P^\mathsf TAP$。Pfaffian 由 (42.3) 乘以 $-1$，新值为 $-1$；行列式乘以 $\det P^2=1$，仍为一。符号差异来自最高阶外形式的坐标排列方向。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3** 矩阵为 $3J\oplus0_2$，所以秩为二，行列式为零。Pfaffian 由四阶展开式各项均为零（或由块乘法性）得到零。更直接地，$\omega_A=3e^1\wedge e^2$，因此
$$
\omega_A\wedge\omega_A
=9e^1\wedge e^2\wedge e^1\wedge e^2=0,
$$
因为有重复一阶因子 $e^1,e^2$。代入四阶定义即证明 Pfaffian 为零，解释了为何一块非零二维交替型不足以产生四阶最高外积。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4** $A^{-1}=(2J)^{-1}=-J/2$，所以补为 $T=D+B^\mathsf T A^{-1}B=3J-J/2=(5/2)J$。由定理 42.5，
$$
\operatorname{Pf}(M)=\operatorname{Pf}(2J)\operatorname{Pf}((5/2)J)=2\cdot5/2=5.
$$
直接读取 $M$ 的上三角六元组为 $(2,1,0,0,1,3)$。四阶展开给 $2\cdot3-1\cdot1+0\cdot0=5$，与块消元完全一致。这里补中的正号来自左下块是 $-B^\mathsf T$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5** 直接乘法给
$$
S^\mathsf TJS=\begin{pmatrix}0&6\\-6&0\end{pmatrix}=6J .
$$
其 Pfaffian 为六，行列式为三十六。原 $\operatorname{Pf}(J)=1$ 且 $\det S=6$，故符合 (42.3)，也满足平方恒等式。若 $S=\operatorname{diag}(1,0)$ 则 $S^\mathsf TJS=0$，两个量均为零；此时 $\det S=0$，所以合同变换公式仍成立。这说明公式对非可逆 $S$ 也有效，而不只是用于改变一组基的可逆矩阵。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1** 行圆盘以 $2,5$ 为圆心，半径分别为 $1,4$；列圆盘圆心不变，半径分别为 $4,1$。特征多项式为
$$
\lambda^2-7\lambda+6=(\lambda-1)(\lambda-6),
$$
故特征值 $1,6$。行圆盘中 $1$ 到中心 $2$ 的距离为 $1$，$6$ 到中心 $5$ 的距离为 $1\le4$；列圆盘中 $1$ 到中心 $2$ 的距离为 $1\le4$，$6$ 到中心 $5$ 的距离为 $1$。两特征值均同时满足行、列圆盘并集包含条件。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2** 前两个行圆盘圆心均为 $0$，半径为 $1,2$，故其并为 $\{z:|z|\le2\}$；第三圆盘中心为 $10$、半径为 $1$，即 $\{z:|z-10|\le1\}$。两组中心相距十，大于半径之和三，互不相交。由定理 43.4，前一组含两个特征值，后一组含一个，均按代数重数计。虽然前一组的外圆盘包含内圆盘，定理不能继续仅凭这个包含关系给内圆盘单独分配一个根。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3** 普通行圆盘均以 $3$ 为中心，半径分别为 $4,1$。第一个半径大于圆心到零点的距离三，故零属于这组圆盘并集，单靠普通圆盘无法排除零。对 $W=\operatorname{diag}(2,1)$，
$$
W^{-1}AW=\begin{pmatrix}3&2\\2&3\end{pmatrix}.
$$
两行半径均为二，严格小于圆心到零点的距离三，所以加权圆盘并集不包含零。由相似性和定理 43.1，原矩阵不以零为特征值，确实可逆。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4** 三行中心分别为 $4,3,5$，半径均为二；实轴上的对应区间是 $[2,6],[1,5],[3,7]$，它们的并为 $[1,7]$。因为实对称矩阵的特征值全实，定理 43.1 给每个特征值在闭区间 $[1,7]$ 中，特别地严格为正。由实谱定理，$A$ 因此正定。这一结论完全不需要精确求解三次特征多项式。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5** 两个圆盘为 $\{z:|z|\le1\}$ 与 $\{z:|z-3|\le1\}$。中心距离三大于半径之和二，所以二者隔离。定理 43.4 给各圆盘恰有一个特征值，按重数计。第一行对角元绝对值零不超过半径一，所以矩阵不满足严格行对角占优；但 $\det A=0\cdot3-1\cdot1=-1\ne0$，实际可逆。因此严格对角占优是排除零特征值的一个充分条件，不能据其失败推导奇异。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1** 第一行绝对值和为 $1+3=4$，第二行为 $2+4=6$，故 $\|A\|_\infty=6$。取 $x=(1,1)^\mathsf T$，因第二行两个元素均正，得到 $Ax=(-2,6)^\mathsf T$；$\|x\|_\infty=1$，而 $\|Ax\|_\infty=6$，所以取得该诱导范数。命题 44.1 给 $\rho(A)\le6$。这里是上界，并未断言存在模恰为六的特征值。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2** 上三角矩阵两个特征值均为 $1/2$，故谱半径 $1/2$。对任意正 $\delta$，
$$
P^{-1}AP=\begin{pmatrix}1/2&10\delta\\0&1/2\end{pmatrix},\qquad
\|A\|_{N_P}=\max\{1/2+10\delta,1/2\}=1/2+10\delta.
$$
因此条件 $1/2+10\delta\le0.51$ 等价于 $10\delta\le0.01$，即 $0<\delta\le1/1000$。每一个这类正权重都定义合法可逆基变换，并可使诱导范数离谱半径至多 $0.01$。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3** $N$ 非零且 $N^2=0$，故两个特征值均为零，$\rho(N)=0$。一次幂的无穷范数为一，所以 $k=1$ 时方根为一；所有 $k\ge2$ 的幂均为零矩阵，方根为零，因此极限恰是零。若某诱导范数恰好达到谱半径，则 $\|N\|_N=0$；但非零向量 $e_2$ 被该矩阵送到 $e_1\ne0$，所以任意诱导范数至少为 $N(e_1)/N(e_2)>0$，矛盾。下确界为零但无法达到。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4** 设 $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$，$N^2=0$。二项式展开给 $k\ge1$ 时
$$
A^k=2^{-k}I+k\,2^{-(k-1)}N.
$$
$k=0$ 时为 $I$。所以
$$
\sum_{k\ge0}A^k=2I+4N=\begin{pmatrix}2&4\\0&2\end{pmatrix},
$$
其中两个系数由 $\sum_{k\ge0}2^{-k}=2$、$\sum_{k\ge1}k2^{-(k-1)}=4$ 得。直接计算 $I-A=(1/2)I-N$，乘以 $2I+4N$ 得 $I-4N^2=I$，故直接求逆与几何级数一致。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5** $I-A=\operatorname{diag}(1/2,2)$ 可逆，唯一不动点为 $(2,1)^\mathsf T$。若取 $x_0=(0,1)^\mathsf T$，则误差 $x_k-x_*=((-2)2^{-k},0)^\mathsf T\to0$，所以收敛。若取 $x_0=(2,0)^\mathsf T$，误差变成 $(0,-(-1)^k)^\mathsf T$，第二坐标在 $0$ 与 $2$ 之间交替，不能收敛。这里 $\rho(A)=1$，不满足小于一条件，故不会对所有初点收敛；但若初始误差恰落在模小于一的特征方向上，仍可能收敛。这正是“全部初始向量”限定的必要性。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1** 对角矩阵的幂逐对角元取幂，故
$$
e^{tA}=\operatorname{diag}(e^{2t},e^{-t}),\qquad
e^{-tA}=\operatorname{diag}(e^{-2t},e^t).
$$
两者相乘为单位矩阵，核对逆关系。行列式为 $e^{2t}e^{-t}=e^t$，也等于 $e^{\operatorname{tr}(tA)}$，因为 $\operatorname{tr}(tA)=t(2-1)=t$。此例的指数全可逆，即使某标量指数随着参数变化可以很小。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2** $A^2=0$，故 $(2A)^2=(3A)^2=0$，各指数级数均在一次项处终止。由 $A+B=3A$ 得
$$
e^{A+B}=I+3A,\quad e^Ae^B=(I+A)(I+2A)=I+3A+2A^2=I+3A.
$$
$A$ 与 $B=2A$ 显然交换，满足定理 45.3 的附加假设，而幂零性使两个指数可精确写成有限多项式，所以无需通过任何数值截断检验恒等式。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3** 写 $J_3(1)=I+N$，其中 $N$ 是超对角线为一的三阶幂零块，有 $N^3=0$。故
$$
e^{tJ_3(1)}=e^t(I+tN+t^2N^2/2)
=e^t\begin{pmatrix}1&t&t^2/2\\0&1&t\\0&0&1\end{pmatrix}.
$$
三个对角元各为 $e^t$，故行列式为 $e^{3t}$。对初值 $(0,0,1)^\mathsf T$，解恰为指数矩阵的最后一列：$e^t(t^2/2,t,1)^\mathsf T$。它显示了三阶 Jordan 链带来的二次、一次和零次多项式因子。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4** $A^{2k}=(-1)^kI,A^{2k+1}=(-1)^kA$，将指数级数按奇偶分开，分别得到 $\cos t,\sin t$。因此
$$
e^{tA}=(\cos t)I+(\sin t)A
=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix}.
$$
直接乘转置，由 $\cos^2t+\sin^2t=1$ 且交叉项相消，得 $(e^{tA})^\mathsf T e^{tA}=I$。其逆也恰为 $e^{-tA}$，与指数逆关系一致。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5** 因 $A^2=0$，$e^{(t-s)A}=I+(t-s)A$。零初值使齐次项消失，故
$$
x(t)=\int_0^t\binom{t-s}{1}\,ds
=\binom{t^2/2}{t}.
$$
其导数为 $(t,1)^\mathsf T$，而 $Ax(t)+b=(t,0)^\mathsf T+(0,1)^\mathsf T=(t,1)^\mathsf T$，二者相同；又 $x(0)=0$。所以满足所有条件，由定理 45.6 它也是唯一解。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1** $N^3=0$，故 $L=\log(I+N)=N-\frac12N^2$。计算 $L^2=N^2$（含 $N^3,N^4$ 的交叉项均为零），$L^3=0$，因此
$$
e^L=I+L+\frac12L^2=I+\left(N-\frac12N^2\right)+\frac12N^2=I+N.
$$
具体的对数矩阵是 $\begin{pmatrix}0&1&-1/2\\0&0&1\\0&0&0\end{pmatrix}$。有限指数和完全恢复原矩阵，没有使用无穷级数近似。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2** 写 $A=3I+N$，其中 $N=\begin{pmatrix}0&2\\0&0\end{pmatrix}$ 且 $N^2=0$。按幂零对数公式取
$$
L=(\log3)I+\tfrac13N
=\begin{pmatrix}\log3&2/3\\0&\log3\end{pmatrix}.
$$
其指数为 $3(I+N/3)=A$，是实矩阵对数。全部特征值均为实数 $\log3$，虚部零在 $(-\pi,\pi)$ 内；又 $A$ 的唯一特征值 $3$ 不在非正实轴上，由定理 46.5 这是唯一主对数。另一个复对数为 $L+2\pi iI$，它与 $L$ 的指数相同，但特征值虚部已不在主条带。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3** $\det A=-4<0$，但任意实矩阵 $L$ 都有 $\det(e^L)=e^{\operatorname{tr}L}>0$，故没有实矩阵对数。复矩阵对数则可取
$$
L=\operatorname{diag}(\log2,\log2+i\pi),
$$
因为指数分别为 $2$ 和 $-2$。$A$ 有负实特征值 $-2$，所以不满足定理 46.5 中谱避开非正实轴的假设；事实上任何标量指数为 $-2$ 的数，其虚部都是奇数倍的 $\pi$，均不在指定开条带内。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4** $A_1$ 可在实数域上对角化，唯一负特征值 $-2$ 的特征空间维数为二，符合命题 46.6 的判据。其一个实对数为
$$
L_1=\begin{pmatrix}
\log2&-\pi&0\\
\pi&\log2&0\\
0&0&\log3
\end{pmatrix}.
$$
前两坐标块指数为 $2(-I_2)$，末坐标指数为三，故 $e^{L_1}=A_1$。$A_2$ 虽然行列式为正，但两个负特征值 $-2,-3$ 各自是一维实特征空间，均违反偶维条件，所以没有实矩阵对数。不能仅把不同的负特征值重数加起来判定。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5** 实正交单位特征基可取 $(1,1)^\mathsf T/\sqrt2$ 与 $(1,-1)^\mathsf T/\sqrt2$，对应正特征值分别为 $3,1$。由命题 46.7，对数在这两个方向上分别取 $\log3,0$。恢复标准坐标得
$$
L=\frac{\log3}{2}\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$
它实对称；沿上述两个方向取指数得到 $3,1$，因此 $e^L$ 在同一正交基中与 $A$ 的对角表示一致，即 $e^L=A$。唯一性只针对实对称（事实上 Hermitian）对数，不禁止另外存在非对称复对数。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1** 不同特征值的坐标分组为第一坐标、第二第三坐标、第四坐标。由命题 47.1，全部交换矩阵形如
$$
\begin{pmatrix}
u&0&0&0\\
0&a&b&0\\
0&c&d&0\\
0&0&0&v
\end{pmatrix}
$$
其中 $u,v,a,b,c,d$ 独立。因此维数为 $1^2+2^2+1^2=6$。例如只令 $b=1$、其他参数均零，可得在第二行第三列有非零条目的矩阵；它与 $A$ 交换，因为两个相应坐标的特征值都为二，但其标准基表示并非对角。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2** 对长度三的源链，令 $v=Ye_3=(u,w)^\mathsf T$。因为 $N_2^3=0$，任何这样的 $v$ 都可作为生成向量的像。定理 47.3 给 $Ye_1=N_2^2v=0$、$Ye_2=N_2v=(w,0)^\mathsf T$、$Ye_3=v$，故
$$
Y=\begin{pmatrix}0&w&u\\0&0&w\end{pmatrix}.
$$
直接相乘给 $N_2Y=YN_3$，均为只有第一行第三列等于 $w$ 的矩阵。参数 $u,w$ 独立，维数为 $\min(2,3)=2$。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3** 若交织方程成立，则由它逐次乘上相应算子得到
$$
(J_2(1)-2I_2)^3Y=Y(J_3(2)-2I_3)^3 .
$$
右端为 $YN_3^3=0$。左因子 $J_2(1)-2I_2$ 为上三角且对角元均为 $-1$，所以它及其三次幂可逆。将等式左乘该三次幂的逆，必得 $Y=0$。这正是不同特征值间不存在非零交织的具体情形。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4** 特征值零的块长为 $(3,2,1)$，活在第一、第二、第三层的块数依次是 $3,2,1$，所以维数贡献 $3^2+2^2+1^2=14$。特征值四的两块均长二，其前两层块数为 $2,2$，贡献 $2^2+2^2=8$。不同特征值之间没有非零交织，故总交换子维数为 $14+8=22$。矩阵阶数为 $3+2+1+2+2=10$。这里数的是线性方程 $AX=XA$ 的自由参数，而不是矩阵自身的阶数。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5** 两阶块自身交换子为 $aI_2+bN_2$，一阶块自身任取标量 $e$。从长度一到长度二的交织矩阵是列 $(c,0)^\mathsf T$；从长度二到长度一时，定理 47.3 令 $v=Ye_2=d$，便有 $Ye_1=N_1v=0$，故行块为 $(0,d)$。合起来得到全部形式
$$
X=\begin{pmatrix}
a&b&c\\
0&a&0\\
0&d&e
\end{pmatrix}.
$$
五个参数自由，和维数公式 $2+1+1+1=5$ 相符。第三行前两列正是题目要求指出的从长度二到长度一的块。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1** 最后一个标准基向量 $e_3$ 是循环向量，因为 $Ae_3=e_2,A^2e_3=e_1$，三者组成基。由引理 48.1，全部交换矩阵为 $aI+bA+cA^2$，即
$$
\begin{pmatrix}a&b&c\\0&a&b\\0&0&a\end{pmatrix}
\qquad(a,b,c\in\mathbb C).
$$
任意两个这样的矩阵都是同一个 $A$ 的多项式，其乘积按多项式乘法计算，交换顺序不变，所以它们两两交换。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2** $A^2=0$ 而 $A\ne0$，故最小多项式为 $m_A(z)=z^2$。块长度 $(2,1)$ 的交换子维数为 $\min(2,2)+\min(2,1)+\min(1,2)+\min(1,1)=5$。双交换子由定理 48.2 恰为 $\mathbb C[A]$，维数等于最小多项式次数二。具体为
$$
aI_3+bA=\begin{pmatrix}a&b&0\\0&a&0\\0&0&a\end{pmatrix}.
$$
这比全部五参数的交换矩阵更严格：两条同特征值链上的标量项必须一致，且不能有额外的跨块变换。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3** 特征值二的最大 Jordan 块长为三，特征值五只有一阶块，所以 $m_A(z)=(z-2)^3(z-5)$，次数四。交换子维数在特征值二处为 $3+2+2+2=9$，在特征值五处为一，合计十；双交换子维数由最小多项式为四。矩阵阶数为 $3+2+1=6$，最小多项式次数小于六，故无循环向量。若三阶块上的幂零多项式为 $a+bt+ct^2$，则二阶块上必须是它模 $t^2$ 的截断 $a+bt$，并不是另选两个任意系数。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4** 取矩阵单位 $X=E_{12},Y=E_{21}$（指定位置为一，其余为零）。它们只作用于同一特征值 $1$ 的前两个坐标，因此均与 $A$ 交换；但 $XY=E_{11}$ 而 $YX=E_{22}$，所以不交换彼此。由定理 48.2，与 $\mathcal C(A)$ 中全部矩阵交换的矩阵恰是 $p(A)$，形如 $\operatorname{diag}(u,u,v)$，其中 $u=p(1),v=p(2)$。反过来任给 $u,v$，可取 $p(z)=u+(v-u)(z-1)$，所以这种形状描述了全部双交换子。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5** 按标准 Jordan 基，$v=(0,1,1)^\mathsf T$，$Av=(1,0,3)^\mathsf T$，$A^2v=(0,0,9)^\mathsf T$。把它们作为三列的矩阵得到
$$
\begin{pmatrix}0&1&0\\1&0&0\\1&3&9\end{pmatrix},
$$
行列式为 $-9\ne0$，所以构成循环基。不同特征值零、三各有一块，最小多项式 $z^2(z-3)$ 的次数为三等于阶数。交换子维数公式给 $2+1=3$；又因存在循环向量，由引理 48.1，交换子就是矩阵多项式代数，故交换性成立。五种刻画在此例中全部满足。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1** 两个谱分别为 $\{1,3\}$ 与 $\{0,2,4\}$，完全不交。逐元素差系数构成矩形
$$
\begin{pmatrix}1&-1&-3\\3&1&-1\end{pmatrix}.
$$
用右端每个元素除以相应位置的差系数，得到
$$
X=\begin{pmatrix}1&-2&-1\\4/3&5&-6\end{pmatrix}.
$$
由于所有差系数均非零，这不仅是一份解，而且是唯一解，符合定理 49.2 的谱分离判据。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2** 左块长度二、右块长度一，谱差 $\Delta=2$，右侧幂零部分为零。有限逆公式只含 $k=0,1$ 两项：
$$
X=\tfrac12 C-\tfrac14 N_2C
=\binom12-\binom10=\binom02 .
$$
直接计算 $AX-XB=AX=\begin{pmatrix}2&1\\0&2\end{pmatrix}(0,2)^\mathsf T=(2,4)^\mathsf T=C$，核对正确。谱差非零，因此该解唯一。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3** 相应的逐槽差系数是
$$
\begin{pmatrix}0&-2\\1&-1\end{pmatrix}.
$$
所以必须有 $c_{11}=0$，且此条件下 $x_{11}$ 自由，其余三项分别唯一确定。对 $C_1$ 有 $c_{11}=0$，全部解为
$$
X=\begin{pmatrix}t&-1\\4&-6\end{pmatrix}\qquad(t\in\mathbb C).
$$
而 $C_2$ 的 $c_{11}=1$，第一个方程为 $0\cdot x_{11}=1$，故无解。共同特征值处的障碍与其他槽位能否求解没有冲突。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4** 左矩阵阶数 $m=3+1+2=6$，右矩阵阶数 $n=2+2=4$。共同特征值只有零，左边在零处块长为三和一，右边在零处只有长度二的块。因此
$$
\dim\ker\mathcal S_{A,B}=\min(3,2)+\min(1,2)=3 .
$$
算子的定义域及值域维数均为 $mn=24$，由秩与零化度公式，其秩为 $24-3=21$。其他不同特征值的块对不贡献齐次自由参数。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5** 令 $Y=(y_1,y_2)^\mathsf T$，则 $YA=(2y_1,2y_2)^\mathsf T$，$BY=(2y_1,5y_2)^\mathsf T$，所以条件只要求 $y_2=0$，$y_1$ 任意。于是
$$
\operatorname{tr}_2(YC)=y_1c_1,
$$
对所有 $y_1$ 均为零当且仅当 $c_1=0$。直接取 $X=(x_1,x_2)$，方程化为 $(0,-3x_2)=(c_1,c_2)$；相容时的全部解为 $X=(t,-c_2/3)$，$t\in\mathbb C$。它与迹判据完全一致。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1** $A$ 的两个特征值互异，命题 50.4 要求右端两个对角元素都为零。$C_1$ 满足，且两个非对角槽的差系数分别为 $1-2=-1$、$2-1=1$，故
$$
X=\begin{pmatrix}u&-3\\4&v\end{pmatrix}
\qquad(u,v\in\mathbb C)
$$
是全部解。$C_2$ 的对角元素分别为一与负一，虽总迹为零，仍违反两个单独的对角条件，因此无解。完整相容条件分别限制各个互异特征空间上的对角块，不能只核对它们的和。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2** 迹 $\operatorname{tr}C=2-2=0$，而
$$
AC=\begin{pmatrix}0&-2\\0&0\end{pmatrix}
$$
也有零迹，故两条幂迹条件满足。按例 50.6 取第一行 $(u,v)$，第二行应为 $(2,3+u)$，得全部解
$$
X=\begin{pmatrix}u&v\\2&3+u\end{pmatrix}.
$$
代回计算 $AX-XA=\begin{pmatrix}2&3\\0&-2\end{pmatrix}$。若改左下元素为一，则 $\operatorname{tr}(AC)=1$，尽管 $\operatorname{tr}C$ 仍为零，方程已经无解。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3** 主对角线和为 $1-2+1=0$，第一条下副对角线和为 $4-4=0$，第二条下副对角线和为 $0$，三条均满足。取第一行为 $(0,0,0)$，由 (50.2) 求第二行为 $(1,2,3)$，第三行为 $(4,-1,7)$，故
$$
X=\begin{pmatrix}0&0&0\\1&2&3\\4&-1&7\end{pmatrix}.
$$
$NX$ 的三行分别为 $(1,2,3),(4,-1,7),(0,0,0)$，$XN$ 的三行分别为 $(0,0,0),(0,1,2),(0,4,-1)$；相减恰得题给 $C$。最后一行的三个方程也由对应副对角线零和保证。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4** 当 $k=0$，$\operatorname{tr}C=0$；当 $k\ge1$，左乘 $A^k$ 消去 $C$ 所在的第一行，所以 $A^kC=0$。因此所有幂迹均为零。取 $Y=E_{21}$，其非零位置连接两个同属特征值零的坐标，故 $YA=AY=0$。而 $YC=E_{21}E_{12}=E_{22}$，所以 $\operatorname{tr}(YC)=1\ne0$。定理 50.1 的完整相容条件失败，交换子方程无解。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5** 唯一特征值零的两个块长为二和一，所以交换子代数维数是 $2+1+1+1=5$。因此 $\dim\ker\operatorname{ad}_A=5$，整个三阶矩阵空间维数九，秩为 $9-5=4$。右端若通过完整迹条件，就有一份特解，全部解为该特解加上五维核，故仿射维数五。对于交换矩阵基 $Y_1,\ldots,Y_5$，任意其他交换矩阵均是它们的线性组合，$\operatorname{tr}(YC)$ 关于 $Y$ 线性，所以五个基迹条件全为零当且仅当全部交换矩阵的迹条件为零。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1** 直接乘得
$$
P^2=\begin{pmatrix}1&2\\0&0\end{pmatrix}=P.
$$
对任意 $(x,y)^\mathsf T$，输出为 $(x+2y,0)^\mathsf T$。因此像为 $\operatorname{span}(e_1)$，而核方程为 $x+2y=0$，核为 $\operatorname{span}((-2,1)^\mathsf T)$。互补投影为
$$
I-P=\begin{pmatrix}0&-2\\0&1\end{pmatrix}.
$$
它的输出为 $y(-2,1)^\mathsf T$，像为原投影的核；它等于零当且仅当 $y=0$，故其核恰是原投影的像。由于像方向与核方向的内积为 $-2$，两空间不正交（等价地 $P^\mathsf T\ne P$），故它是斜投影而不是正交投影。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2** 若 $c(1,2,1)^\mathsf T$ 又属于 $\operatorname{span}(e_1,e_2)$，其第三坐标必须为零，于是 $c=0$。两空间交为零，且维数 $2+1=3$，所以它们是互补子空间。对任意向量 $(a,b,c)^\mathsf T$ 写
$$
(a,b,c)^\mathsf T
=(a-c,b-2c,0)^\mathsf T+c(1,2,1)^\mathsf T.
$$
第一项在 $U_0$，第二项在 $W_0$。斜投影取第一项，因此
$$
P=\begin{pmatrix}
1&0&-1\\0&1&-2\\0&0&0
\end{pmatrix}.
$$
额外核对：前两列说明 $P$ 在 $U_0$ 上恒等；乘 $(1,2,1)^\mathsf T$ 得零；因此它有指定的像和核，而且由互补分解唯一性可知没有别的投影满足这两个条件。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3** $V$ 的两个列向量分别为 $(1,0,-1)^\mathsf T$、$(0,1,-2)^\mathsf T$，与 $(1,2,1)^\mathsf T$ 的内积分别为 $1-1=0$ 和 $2-2=0$。它们由前两个坐标即知线性独立，因此张成二维空间 $W_0^\perp$。另一方面，
$$
U=\begin{pmatrix}1&0\\0&1\\0&0\end{pmatrix},
\qquad V^\mathsf TU=I_2.
$$
基框公式给
$$
P=UV^\mathsf T
=\begin{pmatrix}1&0&-1\\0&1&-2\\0&0&0\end{pmatrix}.
$$
这和上一题从任意向量的互补分解直接得到的矩阵逐项相同。这两个计算没有要求 $V$ 的列正交或单位化，只用到了它们张成核的正交补且构成一组基。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4** 按 $\operatorname{span}(e_1)\oplus\operatorname{span}(e_2)$ 作正交分块，$K$ 是 $1\times1$ 矩阵 $(2)$。由命题 51.4，
$$
\|P\|_2=\sqrt{1+2^2}=\sqrt5,\qquad
\|I-P\|_2=\sqrt5.
$$
第二个等式适用，因为两个互补投影都非零。为了给出取等输入，取
$$
u=\frac{1}{\sqrt5}(1,2)^\mathsf T,
\qquad Pu=(\sqrt5,0)^\mathsf T .
$$
于是 $\|u\|_2=1$，且 $\|Pu\|_2=\sqrt5$，达到上面算出的范数。直接从 $P^\mathsf TP=\begin{pmatrix}1&2\\2&4\end{pmatrix}$ 的最大特征值五同样可得到此向量，它是对应的单位特征向量。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5** 记 $v_\theta=(\cos\theta,\sin\theta)^\mathsf T$，则 $v_\theta$ 是单位向量。$U$ 中的两个单位向量为 $\pm e_1$，它们到线性子空间 $W_\theta$ 的距离相同。$e_1$ 在该直线上的正交分量为 $\cos\theta\,v_\theta$，因此
$$
s(U,W_\theta)^2
=\|e_1-\cos\theta\,v_\theta\|_2^2
=1-\cos^2\theta=\sin^2\theta.
$$
题设区间内 $\sin\theta>0$，故 $s=\sin\theta$，距离公式给 $\|P_\theta\|_2=1/\sin\theta$。当 $\theta=\pi/2$，斜投影退化为范数一的正交投影；当 $\theta\to0^+$，分母趋于零而始终为正，故范数无界。注意 $\theta=0$ 时两子空间不再互补，不能直接把这一极限当作新的投影。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1** 两个矩阵都是对角矩阵，彼此交换；逐坐标计算得
$$
PQ=\operatorname{diag}(0,1,0),\qquad
P+Q-PQ=I_3.
$$
乘积的像为 $\operatorname{span}(e_2)$，核为 $\operatorname{span}(e_1,e_3)$。另一方面，$\operatorname{ran}P=\operatorname{span}(e_1,e_2)$、$\operatorname{ran}Q=\operatorname{span}(e_2,e_3)$，故两个像相交恰为 $\operatorname{span}(e_2)$，其和是整个 $\mathbb R^3$。并空间投影为 $I_3$，像为整个空间，核为零，正是两核 $\operatorname{span}(e_3)$ 和 $\operatorname{span}(e_1)$ 的交。这同时核验了两个交换投影的像与核公式。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2** 由上一题的对角形式直接算得
$$
\begin{aligned}
E_{11}&=\operatorname{diag}(0,1,0),&
E_{10}&=\operatorname{diag}(1,0,0),\\
E_{01}&=\operatorname{diag}(0,0,1),&
E_{00}&=0.
\end{aligned}
$$
前三者的像依次为 $\operatorname{span}(e_2)$、$\operatorname{span}(e_1)$、$\operatorname{span}(e_3)$，且第四个共同分量为零。它们相加在每个对角位置恰出现一次一，所以总和为 $I_3$。同时可直接看出不同标记的对角支持互不重叠，故相应乘积为零。这表明空间被分成三个一维联合分量，其中在 $e_1$ 方向只有 $P$ 保留，在 $e_3$ 方向只有 $Q$ 保留，在 $e_2$ 方向两者均保留。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3** 两个正交投影为
$$
P=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
Q=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$
第二个式子由单位向量 $(1,1)^\mathsf T/\sqrt2$ 与其转置的外积得到。乘法给
$$
PQ=\frac12\begin{pmatrix}1&1\\0&0\end{pmatrix},\qquad
QP=\frac12\begin{pmatrix}1&0\\1&0\end{pmatrix}.
$$
二者在非对角位置不同，因此不交换。进一步计算
$$
(PQ)^2=\frac14\begin{pmatrix}1&1\\0&0\end{pmatrix}
=\frac12PQ\ne PQ.
$$
所以乘积并不幂等。这既是一项直接的计算，也与定理 52.4 的反方向相符；即使两个因子都是正交投影，其任意次序的乘积也未必仍是投影。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4** 直接平方得 $P^2=P$ 与 $Q^2=Q$。两种次序的乘积为
$$
PQ=\begin{pmatrix}1&1\\0&0\end{pmatrix}=Q,\qquad
QP=\begin{pmatrix}1&0\\0&0\end{pmatrix}=P.
$$
因此两个乘积都幂等，但彼此不同，不满足交换性。另一方面，$P+Q=\begin{pmatrix}2&1\\0&0\end{pmatrix}$，其平方为 $\begin{pmatrix}4&2\\0&0\end{pmatrix}=2(P+Q)$，所以和不幂等。这里 $Q^\mathsf T\ne Q$：虽然 $Q$ 是沿指定核到像的线性投影，它并不是正交投影。定理 52.4 要求两个因子都是正交投影，这个前提在本题中缺失，所以没有矛盾。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5** 差为 $P-Q=\begin{pmatrix}0&-1/2\\0&0\end{pmatrix}$，把 $(x,y)^\mathsf T$ 送到 $(-y/2,0)^\mathsf T$。所以它的范数为 $1/2$，在单位向量 $e_2$ 上取到。由公式
$$
T=QP+(I-Q)(I-P)
=\begin{pmatrix}1&-1/2\\0&1\end{pmatrix}.
$$
其行列式为一，故可逆。分别乘法给
$$
TP=\begin{pmatrix}1&0\\0&0\end{pmatrix}
=QT.
$$
所以 $Q=TPT^{-1}$。两矩阵相似，秩相等；也可直接观察到两者的像都是 $\operatorname{span}(e_1)$，故秩均为一。此例中斜投影的核与正交投影的核不同，正说明近邻判据不要求两个投影本身相同。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1** $A$ 的两个非零对角元素给出秩二，核为 $\operatorname{span}(e_2)$。把 $B$ 的列记为 $b_1=(1,1,0)^\mathsf T,b_2=(1,0,1)^\mathsf T,b_3=(0,1,-1)^\mathsf T$，则 $b_3=b_1-b_2$，而 $b_1,b_2$ 线性独立（其后两个坐标分别为 $(1,0),(0,1)$），故 $B$ 也秩二。任意像向量形如 $(s+t,s,t)^\mathsf T$。若此向量在 $\ker A$ 中，则 $s+t=0,t=0$，所以 $s=t=0$。交空间为零，按损失公式 $\operatorname{rank}(AB)=2$。直接计算
$$
AB=\begin{pmatrix}1&1&0\\0&0&0\\0&1&-1\end{pmatrix},
$$
其第一、第三行独立，亦给出秩二，验证了公式。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2** 取三个秩二的对角矩阵
$$
B_0=\operatorname{diag}(0,0,1,1),\quad
B_1=\operatorname{diag}(1,0,1,0),\quad
B_2=\operatorname{diag}(1,1,0,0).
$$
用 $A$ 左乘，只保留前两行，因此对应的乘积分别为零矩阵、$\operatorname{diag}(1,0,0,0)$ 和 $A$，其秩依次为零、一、二。此时 $a=b=2,n=4$，Sylvester 界是 $0\le\operatorname{rank}(AB)\le2$，所以这三个构造实现了界内所有整数值。从几何上看，三个 $B$ 的像分别有二、一、零个独立方向落在 $\ker A=\operatorname{span}(e_3,e_4)$，因此损失维数正好依次为二、一、零。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3** 首先 $AB=\operatorname{diag}(1,0,0)$，$B$ 秩二。在原题的 $C=\operatorname{diag}(1,0,0)$ 下，$BC=C$，$ABC=C$，故不等式左侧为 $1+2=3$，右侧为 $1+1=2$，严格大于。此时
$$
\operatorname{ran}B\cap\ker A=\operatorname{span}(e_2),\qquad
\operatorname{ran}(BC)\cap\ker A=\{0\}.
$$
若换成 $C'=\operatorname{diag}(0,1,0)$，则 $BC'=C'$ 秩一，而 $ABC'=0$，故两侧均为二，取得等号。因为这次 $\operatorname{ran}(BC')=\operatorname{span}(e_2)$，它与 $\ker A$ 的交也等于 $\operatorname{span}(e_2)$，两个交空间完全一致，恰与正文给出的等号判据吻合。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4** 第一、第三列分别为 $(1,0,1)^\mathsf T,(0,1,1)^\mathsf T$，它们线性独立；第二列 $(2,1,3)^\mathsf T$ 恰是两倍第一列加第三列。因此秩为二。取指定两列形成
$$
F=\begin{pmatrix}1&0\\0&1\\1&1\end{pmatrix},
\qquad
G=\begin{pmatrix}1&2&0\\0&1&1\end{pmatrix},
$$
则逐列验证 $FG=M$。$F$ 满列秩，$G$ 的第一、第三列分别为二维坐标单位向量，故满行秩。若另有经过一维空间的线性分解，则两个因子的中间空间维数仅为一，复合秩不超过一，与 $\operatorname{rank}M=2$ 矛盾。因此二维是任何精确线性分解所需要的最小中间维数。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5** 求得 $S^{-1}=\begin{pmatrix}1&-1\\0&1\end{pmatrix}$，因此
$$
FS=\begin{pmatrix}1&1\\0&1\\1&2\end{pmatrix},
\qquad
S^{-1}G=\begin{pmatrix}1&1&-1\\0&1&1\end{pmatrix}.
$$
直接相乘的结果为
$$
(FS)(S^{-1}G)
=\begin{pmatrix}1&2&0\\0&1&1\\1&3&1\end{pmatrix}=M.
$$
亦可由乘法结合律立刻看出 $FSS^{-1}G=FG$。换基把第一组基框的第二列替换为原来两列之和，并相应改变用于表示每个输出的坐标。原映射、其像空间与秩均不改变，中间空间仍为二维；改变的只是这两个独立输出方向的坐标描述。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1** 基矩阵及其逆为
$$
S=\begin{pmatrix}1&3\\2&1\end{pmatrix},\qquad
S^{-1}=\frac15\begin{pmatrix}-1&3\\2&-1\end{pmatrix}.
$$
其逆的两行作用到标准坐标向量上，恰读出在 $(v_1,v_2)$ 中的两个坐标，所以对偶基为
$$
v^1(x,y)=\frac{-x+3y}{5},\qquad
v^2(x,y)=\frac{2x-y}{5}.
$$
直接代入 $v_1,v_2$ 可得 $v^i(v_j)=\delta_{ij}$。对 $\varphi(x,y)=2x+y$，其对偶基系数恰为两次评价 $\varphi(v_1)=4$、$\varphi(v_2)=7$，故 $\varphi=4v^1+7v^2$。展开右侧确为 $(10x+5y)/5=2x+y$，验证唯一的对偶坐标表达。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**54.2** 写一般线性泛函为 $\varphi(x,y,z)=ax+by+cz$。在两生成向量上分别取零要求 $a+b=0,b+c=0$，所以 $a=c=-b$。因此 $U^\circ=\operatorname{span}(e^1-e^2+e^3)$，维数为一。它的公共零空间为
$$
(U^\circ)_\circ=\{(x,y,z)^\mathsf T:x-y+z=0\}.
$$
此方程等价于 $y=x+z$，故任意点写作
$$
(x,x+z,z)^\mathsf T=x(1,1,0)^\mathsf T+z(0,1,1)^\mathsf T\in U.
$$
反之 $U$ 内的任何这种线性组合均满足方程，因此两空间相等。这也核对了二维子空间与一个独立齐次约束之间的关系。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**54.3** 一个线性泛函在 $U$ 上为零必须没有第一、第二坐标系数，因此 $U^\circ=\operatorname{span}(e^3)$；同理 $W^\circ=\operatorname{span}(e^1)$。原空间中的和与交为
$$
U+W=\mathbb R^3,\qquad U\cap W=\operatorname{span}(e_2).
$$
故
$$
(U+W)^\circ=\{0\},\qquad
(U\cap W)^\circ=\operatorname{span}(e^1,e^3).
$$
对偶空间中的 $e^1,e^3$ 线性独立，故 $U^\circ\cap W^\circ=\{0\}$、$U^\circ+W^\circ=\operatorname{span}(e^1,e^3)$，与上面两个湮灭子完全对应。原先的求和操作变成对偶中的相交，原先的相交操作则变成求和，体现了集合包含关系方向的反转。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**54.4** 用标准基与相应对偶基，$A^\vee$ 的矩阵为
$$
\begin{pmatrix}1&2\\2&4\\3&6\end{pmatrix}.
$$
把 $\mathbb R^2$ 的对偶坐标记为 $(s,t)$，它被送到 $(s+2t)(1,2,3)^\mathsf T$。故 $\operatorname{ran}A^\vee=\operatorname{span}(e^1+2e^2+3e^3)$，而 $\ker A^\vee=\operatorname{span}(-2f^1+f^2)$，其中 $e^i,f^i$ 分别为两空间的标准对偶基。另一方面，
$$
\ker A=\{(x,y,z):x+2y+3z=0\},\quad
\operatorname{ran}A=\operatorname{span}((1,2)^\mathsf T).
$$
$\ker A$ 为一个二维超平面，定义它的非零泛函 $e^1+2e^2+3e^3$ 张成整个一维湮灭子；$\operatorname{ran}A$ 的湮灭子由 $s+2t=0$ 刻画，恰为 $\operatorname{span}(-2f^1+f^2)$。因此两条像核对偶公式均得到直接核对。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5** 线性泛函 $\varphi(x,y)=ax+by$ 能在商空间上有良好定义当且仅当它在 $U$ 上恒为零，即 $a+b=0$。所以全体可下降的泛函形如 $\varphi(x,y)=a(x-y)$。商空间与 $\mathbb R$ 的同构可取
$$
\lambda((x,y)+U)=x-y .
$$
添加同一个 $(t,t)$ 到代表元不改变这个值；若值为零则 $(x,y)\in U$，故单射；任意实数 $c$ 是 $(c,0)+U$ 的像，故满射。对 $\rho(t,t)=t$，两个可选延拓是 $\varphi_1(x,y)=x$、$\varphi_2(x,y)=y$。它们在 $U$ 上都给 $t$，而差 $\varphi_1-\varphi_2$ 为 $x-y$，属于 $U^\circ$。所以两种延拓对应同一个 $V^*/U^\circ$ 元素。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**55.1** 任意向量可以写成
$$
(x,y,z)^\mathsf T
=z(1,1,1)^\mathsf T+(x-z)e_1+(y-z)e_2.
$$
第一项属于 $U$，在商空间中变为零，故任意陪集可由 $e_1+U,e_2+U$ 线性生成。若 $a(e_1+U)+b(e_2+U)=U$，则 $(a,b,0)^\mathsf T$ 必属于 $U$，即等于 $(t,t,t)^\mathsf T$ 对某个 $t$ 成立，比较第三坐标知 $t=0$、进而 $a=b=0$。所以两陪集线性无关，构成一组基。由最初分解可直接读出任意给定陪集的坐标：
$$
[(x,y,z)^\mathsf T+U]=(x-z,y-z)^\mathsf T.
$$
若给代表元三个坐标同时加上相同实数，这两个差均不变，因此该坐标也确实与代表元无关。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**55.2** 核由方程 $x+y=0,\ y+z=0$ 刻画，因此 $\ker T=\operatorname{span}((1,-1,1)^\mathsf T)$。对任意 $(a,b)\in\mathbb R^2$，取输入 $(a,0,b)$ 就得到 $T(a,0,b)=(a,b)$，所以像为整个 $\mathbb R^2$。第一同构定理给出
$$
\mathbb R^3/\operatorname{span}((1,-1,1)^\mathsf T)\longrightarrow\mathbb R^2,
\qquad (x,y,z)^\mathsf T+\ker T\longmapsto(x+y,y+z).
$$
它良好定义，因为沿核方向改换代表元不会改变输出。若想沿 $U'=\operatorname{span}((1,1,1)^\mathsf T)$ 的商下降，则须满足 $U'\subseteq\ker T$。但是 $T(1,1,1)=(2,2)\ne0$，故该包含失败，不存在满足下降分解式的线性映射。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**55.3** 两个子空间的和包含四个标准基向量，因此 $U+W=\mathbb R^4$；交的向量既不能有第四坐标，也不能有第一坐标，因此 $U\cap W=\operatorname{span}(e_2,e_3)$。左边商空间 $U/(U\cap W)$ 由 $e_1+(U\cap W)$ 单独生成且该陪集非零，故构成一组基。右边商空间 $(U+W)/W=\mathbb R^4/W$ 的基是 $e_1+W$：其余三个标准基向量均属于 $W$，全部被消去。第二同构定理恰将
$$
e_1+(U\cap W)\longmapsto e_1+W.
$$
两边都只保留第一坐标；不仅维数均为一，上述映射还给出了基的显式对应。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**55.4** 在 $\mathbb R^3/U$ 中，第一标准基向量变为零，后两者的陪集 $e_2+U,e_3+U$ 独立并生成全空间，因此是商空间的一组基。$W/U$ 恰是其中由 $e_2+U$ 生成的直线。所以再取商后，唯一必要的基为 $(e_3+U)+(W/U)$；任意两次取商的元素满足
$$
((x,y,z)^\mathsf T+U)+(W/U)
=z\bigl((e_3+U)+(W/U)\bigr).
$$
直接取商 $\mathbb R^3/W$ 只保留 $e_3+W$，其坐标也是 $z$。第三同构定理将上述二次商的基送到 $e_3+W$，因而在两个一维空间中保留的第三坐标完全相同。第一、第二坐标分别在第一次和第二次取商中被消去。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**55.5** 对 $e_1,e_2$ 直接计算 $Te_1=2e_1$、$Te_2=e_1+3e_2$，两者都在 $U$ 中，因此 $T(U)\subseteq U$，$U$ 不变。在 $U$ 的指定基 $(e_1,e_2)$ 下，限制算子为
$$
[T|_U]=\begin{pmatrix}2&1\\0&3\end{pmatrix}.
$$
商空间 $V/U$ 由 $e_3+U$ 生成；由于 $Te_3=4e_1+5e_2+6e_3$，取商后前两项消失，得到 $\widetilde T(e_3+U)=6(e_3+U)$。故商算子的矩阵是 $(6)$。两个矩阵合起来遗漏了右上块 $\begin{pmatrix}4\\5\end{pmatrix}$，这些条目描述从所选补方向 $e_3$ 进入 $U$ 的分量，并未在限制矩阵或商矩阵中单独记录。

</div>

## 第五十六章

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**56.1** 若 $i(t)=(t,0,t)=0$，则 $t=0$，所以 $i$ 单射。任意输出 $(a,b)$ 都有原像 $(a,b,0)$，故 $p$ 满射。其核方程为 $x-z=0,y=0$，因此
$$
\ker p=\{(t,0,t):t\in\mathbb R\}=\operatorname{ran}i.
$$
三项条件齐备，故给出短正合列。定义 $s(a,b)=(a,b,0)$，它由坐标线性给出，且对每个 $(a,b)\in\mathbb R^2$，
$$
p(s(a,b))=(a-0,b)=(a,b).
$$
所以 $ps=\operatorname{id}_{\mathbb R^2}$，它是截面。它的像是坐标平面 $z=0$，与 $\ker p$ 只交于零，且两者维数之和为三，正对应分裂所要求的直和分解。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**56.2** 对任意 $(x,y,z)$，由给定截面得到唯一分解
$$
(x,y,z)=i(z)+s(x-z,y).
$$
因此与此截面相容的退缩必为 $r(x,y,z)=z$。直接验证 $ri(t)=r(t,0,t)=t$，且 $rs(a,b)=r(a,b,0)=0$，符合要求。进一步，对任意 $(x,y,z)$，
$$
ir(x,y,z)=(z,0,z),\qquad
sp(x,y,z)=(x-z,y,0).
$$
两项之和为 $(x,y,z)$，所以 $ir+sp=\operatorname{id}_{\mathbb R^3}$。由于 $ir$ 保留核方向而消去截面所选的方向，$sp$ 恰相反，它们亦是两个互补的斜投影。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**56.3** 条件 $ps=\operatorname{id}_{\mathbb R^2}$ 强迫 $s(a,b)$ 的后两个坐标分别等于 $a,b$。其第一坐标是 $\mathbb R^2\to\mathbb R$ 的线性泛函，故可以且只能写成 $\alpha a+\beta b$，其中 $\alpha,\beta\in\mathbb R$ 任意。因此全部截面为
$$
s_{\alpha,\beta}(a,b)=(\alpha a+\beta b,a,b).
$$
这与固定截面 $s_{0,0}$ 的差为 $i(\alpha a+\beta b)$，恰对应命题 56.4。对于该截面，任意向量分解为
$$
(x,y,z)=i(x-\alpha y-\beta z)+s_{\alpha,\beta}(y,z),
$$
故唯一相容退缩为 $r_{\alpha,\beta}(x,y,z)=x-\alpha y-\beta z$。代入 $i(t)$ 得 $t$，代入 $s_{\alpha,\beta}(a,b)$ 得零，直接验证两个退缩条件。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**56.4** 交错维数公式给 $2-5+\dim V_2-4=0$，因此 $\dim V_2=7$。设三条内部映射依次为 $d_0,d_1,d_2$，由于首个单射、最后一个满射，可知 $\operatorname{rank}d_0=2,\ \operatorname{rank}d_2=4$。在 $V_1$ 处正合，故 $\ker d_1$ 维数为二，于是 $\operatorname{rank}d_1=5-2=3$；这也给出 $V_2$ 上的核维数三。显式构造取
$$
V_0=\mathbb R^2,\quad V_1=\mathbb R^2\oplus\mathbb R^3,\quad
V_2=\mathbb R^3\oplus\mathbb R^4,\quad V_3=\mathbb R^4.
$$
令三条映射依次为 $u\mapsto(u,0)$、$(u,v)\mapsto(v,0)$、$(v,w)\mapsto w$。第一条单射，最后一条满射，且每条进入的像恰为随后离开的核，所以它们确实组成所需的有限正合列。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**56.5** 写 $[b]=\begin{pmatrix}A&B\\C&D\end{pmatrix}$，其中各项均为实数。第一交换条件 $b(i(t))=i(2t)$ 对任意 $t$ 成立，即 $(At,Ct)=(2t,0)$，故 $A=2,C=0$。第二交换条件 $p(b(x,y))=3p(x,y)$ 对任意 $x,y$ 成立，即 $Cx+Dy=3y$，故 $D=3$，与 $C=0$ 一致。参数 $B$ 不被两个条件限制，所以全部矩阵为
$$
[b]=\begin{pmatrix}2&\lambda\\0&3\end{pmatrix},\qquad\lambda\in\mathbb R.
$$
行列式恒为六，故一定可逆，即 $b$ 必为同构。虽然两端映射已完全确定且均为同构，但中间映射仍可有不同右上条目；定理 56.7 保证中间的可逆性而非唯一性，这一点从本题显式计算也很清楚。

</div>

## 第五十七章

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**57.1** 将 $A$ 写成 $\{(1,y,z):y,z\in\mathbb R\}$，将 $B$ 写成 $\{(x,1,z):x,z\in\mathbb R\}$，可直接读出交为
$$
A\cap B=\{(1,1,z):z\in\mathbb R\}
=(1,1,0)+\operatorname{span}(e_3).
$$
因此相交为一条仿射直线，仿射维数为一。也可用命题 57.2 核对：两个方向空间的交恰由 $e_3$ 张成，且 $(1,1,0)$ 是公共点。另一方面，$e_2+\operatorname{span}(e_2,e_3)$ 中每个向量首坐标均为零，但 $A$ 中首坐标均为一，故不交。它们方向空间相同，两个基点之差 $e_2-e_1$ 不属于该方向空间，所以相交判据也直接给出不交结论。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**57.2** 两个差向量为 $p_1-p_0=(2,0)$ 与 $p_2-p_0=(0,3)$。它们线性无关（对应二维矩阵行列式为六），所以三点仿射无关。将 $(2,2)-p_0=(1,1)$ 在这两个方向上展开：
$$
(1,1)=\frac12(2,0)+\frac13(0,3).
$$
由此 $\lambda_1=1/2,\lambda_2=1/3$，而 $\lambda_0=1-1/2-1/3=1/6$。核对系数和为一；进一步直接组合得
$$
\tfrac16(1,1)+\tfrac12(3,1)+\tfrac13(1,4)=(2,2).
$$
所以这组三个系数就是唯一重心坐标。这里所有系数非负，也说明该点位于三点的凸包中，但求重心坐标本身没有预先要求非负性。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**57.3** 按题目所列点的顺序，增广矩阵为
$$
M=\begin{pmatrix}0&1&0&1\\0&0&1&1\\1&1&1&1\end{pmatrix}.
$$
它的前三列线性独立（前三列形成的方阵行列式为一），第四列等于第二列加第三列减第一列。因此 $\operatorname{rank}M=3$，仿射包维数为二。目标 $(1/2,1/2)$ 可写成第一、第四点的等权平均，也可写成第二、第三点的等权平均，所以两组重心系数为
$$
(1/2,0,0,1/2),\qquad (0,1/2,1/2,0).
$$
它们的和均为一且组合点相同。由于增广矩阵列不独立，存在不全为零的仿射齐次关系，所列两组正是相差一个这样的关系，故重心坐标不唯一。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**57.4** 写 $F(v)=Lv+b$。由 $F(0,0)=(1,2)$ 知 $b=(1,2)^\mathsf T$。再计算
$$
Le_1=F(e_1)-b=(2,0)^\mathsf T,\qquad
Le_2=F(e_2)-b=(-1,3)^\mathsf T.
$$
故在线性部分的标准坐标下，
$$
L=\begin{pmatrix}2&-1\\0&3\end{pmatrix},
\qquad F(x,y)=(2x-y+1,3y+2).
$$
代入目标输入 $(2,1)$ 得 $F(2,1)=(4,5)$。原三个点 $(0,0),e_1,e_2$ 仿射无关，因此仿射插值定理保证此映射就是满足给定条件的唯一仿射映射。线性部分的两列由指定点的像差确定，而非直接取其像作为列。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**57.5** 线性部分为 $L(x,y,z)=(x+y,2z)$，固定平移为 $(1,-3)$。任意目标 $(a,b)$ 可通过输入 $(a-1,0,(b+3)/2)$ 得到，所以像为整个 $\mathbb R^2$。要使输出等于 $(4,1)$，方程为
$$
x+y=3,\qquad2z=4.
$$
因而全部原像是
$$
\{(3-t,t,2):t\in\mathbb R\}
=(3,0,2)+\operatorname{span}((-1,1,0)).
$$
该集合是一条仿射直线，仿射维数为一；其方向恰为 $\ker L$，由核方程亦可直接验证。取具体原像 $(3,0,2)$，有 $F(3,0,2)=(3+0+1,4-3)=(4,1)$，与目标一致。

</div>

## 第五十八章

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**58.1** 三点的两个基点差向量为 $(4,0),(0,2)$，显然线性无关。对平面点 $(x,y)$，按后两个点分别取系数 $x/4,y/2$，第一个点的系数由和为一决定。因此三个重心坐标为
$$
1-\frac x4-\frac y2,\qquad\frac x4,\qquad\frac y2.
$$
非负判据给三角形为 $x\ge0,y\ge0,x/4+y/2\le1$ 的公共解集。点 $(1,1)$ 的坐标为 $(1/4,1/4,1/2)$，全部非负，故在凸包内。点 $(3,1)$ 的坐标为 $(-1/4,3/4,1/2)$，第一个系数为负。由于重心坐标唯一，不存在另一组全部非负的表示，所以该点不属于凸包。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**58.2** 按题目顺序记四点为 $p_1,p_2,p_3,p_4$，中心点 $x=(1/2,1/2)$ 可由每点系数 $1/4$ 得到。注意 $p_1-p_2-p_3+p_4=0$，关系系数为 $c=(1,-1,-1,1)$，其和也为零。按照 Carathéodory 定理的消元步骤，取 $t=\min_{c_i>0}\lambda_i/c_i=1/4$。于是
$$
\lambda'=(1/4,1/4,1/4,1/4)-\tfrac14(1,-1,-1,1)
=(0,1/2,1/2,0).
$$
全部新系数非负且和为一，组合点为 $\frac12(1,0)+\frac12(0,1)=(1/2,1/2)$，未改变。删除两个零系数项便只用两个点（小于平面一般上界三个）表示该中心点。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**58.3** $S$ 是紧区间 $[0,1]$ 在连续映射 $t\mapsto(t,t^2)$ 下的像，因此非空且紧。由推论 58.5，有限维欧氏空间中紧集的凸包紧，所以 $\operatorname{conv}S$ 紧。选曲线两个端点 $(0,0),(1,1)$，其均值 $x=(1/2,1/2)$ 是凸组合，故在凸包内；但曲线上第一坐标为 $1/2$ 的点第二坐标必为 $1/4$，因此 $x$ 不在 $S$ 中。由于 $S\subseteq\mathbb R^2$，Carathéodory 定理保证任何凸包点可由至多三个曲线点的非负组合表示。例如本题新增的点已经只需两个曲线点表示，而三点是适用于任意凸包点的一般维数上界。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**58.4** 猜测最近点为 $p=(0,3)\in C$，则 $x-p=(-2,0)$。任意 $z=(u,v)\in C$ 都满足 $u\ge0$，于是
$$
\langle x-p,z-p\rangle=-2u\le0.
$$
因此由定理 58.6 的充要条件，$p$ 确为唯一最近点，距离为二。按推论 58.7 取 $a=x-p=(-2,0)$，$\alpha=\langle a,p\rangle=0$，$\beta=\langle a,x\rangle=4$。对每个 $z=(u,v)\in C$ 都有 $\langle a,z\rangle=-2u\le0<4=\langle a,x\rangle$。所以分隔直线可取 $\langle a,z\rangle=2$，即 $u=-1$；整个第一象限位于 $u\ge0$，外点则有首坐标 $-2$，严格分居这条直线的两边。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**58.5** 取线段的右端点 $p=(1,0)$，则 $x-p=(2,2)$。对于每个 $z=(t,0)$，$0\le t\le1$，有
$$
\langle x-p,z-p\rangle=2(t-1)\le0.
$$
由最近点充要条件，$p$ 是唯一最近点，距离为 $\|x-p\|_2=\sqrt8=2\sqrt2$。令 $a=(2,2)$，其在 $p$ 与 $x$ 的评价分别为 $\alpha=2,\beta=10$。取中间值六，对应分离直线
$$
2u+2v=6,\quad\text{即 }u+v=3.
$$
在线段上 $u+v=t\le1<3$，而在外点 $x=(3,2)$ 上 $u+v=5>3$。因此整条线段与外点确实严格位于该直线两侧。

</div>

## 第五十九章

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**59.1** 对正半轴 $C$，有 $P_C(t)=\max(t,0)$，故 $P_C(x)=0,\ P_C(y)=2$，残差分别为 $R_C(x)=-3,\ R_C(y)=0$。于是输入差、投影差和残差差依次为
$$
d=-5,\qquad u=-2,\qquad v=-3.
$$
式 (59.2) 左侧为 $u^2=4$，右侧为 $ud=10$，严格小于；式 (59.3) 左侧为 $u^2+v^2=4+9=13$，右侧为 $d^2=25$，同样严格小于。两者都有余量，是因为一维内积 $uv=6$ 严格为正，并非正交分解。投影的非扩张界在这里是 $2\le5$，也不取等。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**59.2** 对 $x=(3,4)$，$\|x\|=5>2$，故按闭球的径向投影公式
$$
P_C(x)=\frac25(3,4)=(6/5,8/5),\qquad R_C(x)=(9/5,12/5).
$$
另一个输入 $y=(0,1)$ 已在闭球内，所以 $P_C(y)=y,\ R_C(y)=(0,0)$。于是投影差为 $(6/5,3/5)$，其平方范数为 $36/25+9/25=9/5$。输入差为 $(3,3)$，平方范数为十八。因此 $\|P_C(x)-P_C(y)\|=3/\sqrt5<3\sqrt2=\|x-y\|$，直接验证非扩张性。还可核对共同平方界：残差差的平方范数为九，故两个平方范数之和为 $9/5+9=54/5<18$。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**59.3** 取法向量 $a=(1,2)$ 和 $b=4$。输入 $x=(4,2)$ 满足 $\langle a,x\rangle=8>4$，故在半空间外部，使用半空间投影公式。由于 $\|a\|^2=5$，
$$
p=x-\frac{8-4}{5}(1,2)=(16/5,2/5).
$$
代入边界方程，有 $16/5+2(2/5)=4$，恰在边界。残差为 $R_C(x)=(4/5,8/5)$，故距离为
$$
\|R_C(x)\|=\sqrt{(4/5)^2+(8/5)^2}=\frac4{\sqrt5}.
$$
对任意 $z\in C$，变分内积等于 $\frac45(\langle a,z\rangle-4)\le0$，进一步由最近点判据直接核验该 $p$ 的唯一极小性。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**59.4** 投影为截断函数：
$$
P_C(t)=\begin{cases}0,&t<0,\\t,&0\le t\le1,\\1,&t>1.\end{cases}
$$
故平方距离写作
$$
D_C(t)=\begin{cases}t^2/2,&t<0,\\0,&0\le t\le1,\\(t-1)^2/2,&t>1.\end{cases}
$$
在三个开区间上求导依次得 $t,0,t-1$，正是 $t-P_C(t)$。在端点零，左右差商分别趋于零（左侧函数差为 $t^2/2$，右侧函数差恒为零）；在端点一，左右差商也都趋于零（右边函数差为 $(t-1)^2/2$）。因此两个端点的导数都存在且等于零，与 $0-P_C(0)=1-P_C(1)=0$ 完全相符。虽然投影本身在截断端点处不可微，平方距离仍处处可微。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**59.5** 半空间 $C$ 保留第一坐标，将负的第二坐标投影到零，因此 $P_C(x)=(1,0)$，$P_C(y)=(3,0)$。两个残差为 $(0,-2),(0,-1)$，故
$$
D_C(x)=2,\qquad D_C(y)=\tfrac12,\qquad
\nabla D_C(x)=(0,-2).
$$
输入差为 $h=y-x=(2,1)$，其与梯度的内积为 $-2$。于是 (59.4) 的中间表达式为
$$
D_C(y)-D_C(x)-\langle\nabla D_C(x),h\rangle
=\tfrac12-2+2=\tfrac12.
$$
而右侧界为 $\|h\|^2/2=(4+1)/2=5/2$。于是 $0\le1/2\le5/2$，所需两个不等式均成立，且这次都未取得等号。

</div>

## 第六十章

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**60.1** 两个冗余点可表示为
$$
(1,0)=\tfrac12(0,0)+\tfrac12(2,0),
\qquad
(1/2,1/2)=\tfrac12(0,0)+\tfrac14(2,0)+\tfrac14(0,2).
$$
所以删除它们不改变凸包，剩下的三个生成点围成三角形。对 $(0,0)$，取方向 $(-1,-1)$，它在该方向的函数值为零，其余两点均为负二，因此它不可能用其余两点的凸组合表示。对 $(2,0)$，取方向 $(1,0)$，函数值为二，其余两点均为零；同理它不能由其他两点的凸组合表示。对 $(0,2)$，用方向 $(0,1)$ 完成相同判断。根据定理 60.2，三点均为极点；又由于极点必来自生成点集，故不存在别的极点。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**60.2** 四顶点为 $(0,0),(2,0),(0,3),(2,3)$，沿 $(a,b)$ 的函数值分别为 $0,2a,3b,2a+3b$。故
$$
h_P(a,b)=\max(0,2a,3b,2a+3b)
=2\max(a,0)+3\max(b,0).
$$
最后一个等式成立是因为两个坐标可以分别按各自系数的符号决定是否取上端点。方向 $(1,0)$ 下，达到最大值二的顶点是 $(2,0),(2,3)$，故支撑面为 $\{(2,v):0\le v\le3\}$，即右侧整条边。方向 $(-1,1)$ 下，四值依次为 $0,-2,3,1$，只有 $(0,3)$ 达到三，于是对应支撑面为单点 $\{(0,3)\}$。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**60.3** 对顶点 $p_0=(0,0)$，取 $a_0=(-1,-1)$，三个顶点的函数值依次为 $0,-2,-3$，仅 $p_0$ 达到最大值。对 $p_1=(2,0)$，取 $a_1=(1,0)$，三个函数值为 $0,2,0$，仅 $p_1$ 最大。对 $p_2=(0,3)$，取 $a_2=(0,1)$，对应值为 $0,0,3$，仅 $p_2$ 最大。根据定理 60.4，每个方向的支撑面是达到最大值的生成点的凸包，因此
$$
F_P(a_0)=\{p_0\},\qquad F_P(a_1)=\{p_1\},\qquad F_P(a_2)=\{p_2\}.
$$
三种方向都具有严格最大差，所以每个顶点都能被某个线性函数单独支撑。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**60.4** 两线段任意元素之和形如 $(t,0)+(0,s)=(t,s)$，其中 $0\le t\le1,\ 0\le s\le2$。反过来该矩形中的每个点都可由此方式得到，因此 $C+D=[0,1]\times[0,2]$。在方向 $(a,b)$ 上，线性函数 $at+bs$ 的最大值可分别对 $t,s$ 求得：
$$
h_{C+D}(a,b)=\max(a,0)+2\max(b,0).
$$
另外 $h_C(a,b)=\max(a,0)$，因为第二坐标恒为零；$h_D(a,b)=2\max(b,0)$，因为第一坐标恒为零。两式之和恰为上述矩形支撑函数，核验了 $h_{C+D}=h_C+h_D$。即使 $a$ 或 $b$ 为负，选择对应端点零即可达最大值，故公式无需假设方向系数非负。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**60.5** 取 $a=(1,1)$。三个顶点在该方向的线性函数值分别为零、一、一，所以由有限凸包支撑公式，$h_P(a)=1$。但外点 $x=(1,1)$ 有 $\langle a,x\rangle=2>1$，满足题目所需的严格关系。对应支撑半空间为
$$
\{(u,v):u+v\le1\}.
$$
全部三个顶点都满足该不等式，而且任意凸组合的线性函数值不超过顶点最大值一，所以整个 $P$ 被该半空间包含。外点却不属于此半空间。支撑面为连接 $(1,0),(0,1)$ 的斜边；严格分离也可以取更靠外的直线 $u+v=3/2$，此时所有 $P$ 中点的坐标和不超过一，而外点坐标和为二，确实位于两边。

</div>

## 第六十一章

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**61.1** 两个前序向量长度平方均为五，且内积 $1\cdot2+2\cdot(-1)=0$，故彼此正交且非零。第三个向量恰为 $v_1+v_2$，因此其长度平方为十，与前两个向量的内积分别为五。Gram 矩阵即
$$
G=5\begin{pmatrix}1&0&1\\0&1&1\\1&1&2\end{pmatrix}.
$$
前两个向量独立且已张成 $\mathbb R^2$，所以 $\operatorname{rank}G=2$。任意系数列 $(a,b,c)^\mathsf T$ 对应的向量组合为 $(a+c)v_1+(b+c)v_2$，其为零当且仅当 $a+c=b+c=0$。因此 $\ker G=\operatorname{span}((-1,-1,1)^\mathsf T)$，对应唯一独立线性关系 $-v_1-v_2+v_3=0$。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**61.2** 第一矩阵可直接写为
$$
G=(3\ \ 2)^\mathsf T(3\ \ 2).
$$
故它半正定且秩一，是实数直线上两个向量 $(3),(2)$ 的 Gram 矩阵。由最低实现维数等于秩，必须至少一维，此构造恰好达到最小维数。对于 $H$，取 $c=(1,-1)^\mathsf T$，得到
$$
c^\mathsf T Hc=1-6+4=-1<0.
$$
所以 $H$ 不半正定，不可能成为 Gram 矩阵。也可从内积角度看，若存在对应向量，它们的长度分别为一和二，却要求内积为三，超出 Cauchy–Schwarz 的长度乘积二；两种判断得到一致结论。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**61.3** 第一组前两个向量 $e_1,e_2$ 均单位且正交，第三个为它们的和。第二组的前两个向量 $(0,1)^\mathsf T,(-1,0)^\mathsf T$ 同样为标准正交组，第三个 $(-1,1)^\mathsf T$ 又恰是它们之和。因此两组的 Gram 矩阵均为
$$
G=\begin{pmatrix}1&0&1\\0&1&1\\1&1&2\end{pmatrix}.
$$
等距映射将标准基送到第二组对应的向量，所以其矩阵为
$$
T=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$
直接核对 $T^\mathsf TT=I_2$，且 $T(e_1+e_2)=(-1,1)^\mathsf T$，满足全部指定对应关系。由于第一组已张成整个平面，这个线性等距映射在环境空间中也唯一。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**61.4** 两列分别为 $(1,0)^\mathsf T,(1,2)^\mathsf T$，平方范数为一、五，内积为一。因此
$$
G=V^\mathsf TV=\begin{pmatrix}1&1\\1&5\end{pmatrix},
\qquad\det G=5-1=4.
$$
平方范数乘积为五，故 $0\le4<5$，Hadamard 的 Gram 形式不等式严格成立。因为两列内积为一而非零，且两列都非零，所以定理 61.5 的等号条件不满足。也可以直接从正交化看出：第一列长度为一，第二列减去沿第一列的投影后成为 $(0,2)^\mathsf T$，残差长度二严格小于原长度 $\sqrt5$，平方残差乘积为四，恰是 Gram 行列式。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**61.5** 前两个向量都是 $e_1$，第三个为零，因此
$$
G=\begin{pmatrix}1&1&0\\1&1&0\\0&0&0\end{pmatrix},
\qquad \det G=0.
$$
平方范数乘积为 $1\cdot1\cdot0=0$，故不等式 (61.2) 在本例取等。然而前两个向量的内积为一，明显不正交，整个向量组也不两两正交。定理 61.5 的等号刻画明确要求所有向量非零；第三向量是零向量，使这个前提缺失。它同时迫使 Gram 行列式和右侧范数乘积均为零，故这种取等不再提供关于其余向量是否正交的信息。

</div>

## 第六十二章

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**62.1** 第一枢轴为 $a=4>0$，第一列的下方元素为 $b=2$，对应右下 Schur 补为
$$
S=5-2^2/4=4>0.
$$
因此矩阵正定，按 Cholesky 的分块构造，
$$
L=\begin{pmatrix}\sqrt4&0\\2/\sqrt4&\sqrt4\end{pmatrix}
=\begin{pmatrix}2&0\\1&2\end{pmatrix}.
$$
直接相乘得
$$
LL^\mathsf T
=\begin{pmatrix}2&0\\1&2\end{pmatrix}
\begin{pmatrix}2&1\\0&2\end{pmatrix}
=\begin{pmatrix}4&2\\2&1+4\end{pmatrix}
=A.
$$
它是下三角矩阵且两对角元素严格正，因此由定理 62.1，正是指定约定下唯一的 Cholesky 因子。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**62.2** 前导主子式分别为
$$
\Delta_1=1,\qquad\Delta_2=1\cdot5-2\cdot2=1,\qquad
\Delta_3=1(25-4)-2(10)=1.
$$
三者均严格正，故由定理 62.3，$A$ 正定。对角元素的平方（正枢轴）为 $\Delta_j/\Delta_{j-1}=1$ 对 $j=1,2,3$ 均成立，所以 $L_{jj}=1$。第一列下方元素为二、零。第二列的第三行元素由递推式得 $L_{32}=(2-0\cdot2)/1=2$。因此
$$
L=\begin{pmatrix}1&0&0\\2&1&0\\0&2&1\end{pmatrix}.
$$
相乘后第一行是 $(1,2,0)$，第二行是 $(2,5,2)$，第三行是 $(0,2,5)$，确得题给矩阵，且三个对角平方均如主子式比值所示。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**62.3** 上一题所得 $L$ 的三个对角元素全是一。按照正文的构造，$D_0=\operatorname{diag}(L_{11},L_{22},L_{33})=I_3$，故
$$
M=LD_0^{-1}=\begin{pmatrix}1&0&0\\2&1&0\\0&2&1\end{pmatrix},
\qquad D=D_0^2=I_3 .
$$
于是 $MDM^\mathsf T=LL^\mathsf T=A$，确为单位下三角与正对角形式。若存在另一分解 $A=M'D'(M')^\mathsf T$，其中 $M'$ 单位下三角且 $D'$ 正实对角，则 $M'\sqrt{D'}$ 具有正对角元素并是 $A$ 的下三角 Cholesky 因子。由唯一性必须等于 $L$，比较对角得 $\sqrt{D'}=I_3$，所以 $D'=I_3$，再回代得 $M'=L=M$。这说明唯一性依赖所规定的单位三角与正对角约定。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**62.4** 第一列为 $v_1=(1,0,0)^\mathsf T$，已经为单位向量，取 $q_1=v_1$。第二列为 $v_2=(1,2,0)^\mathsf T$，其沿 $q_1$ 的系数为一，残差为 $(0,2,0)^\mathsf T$、长度二，故 $q_2=(0,1,0)^\mathsf T$。因此薄 QR 分解为
$$
Q=\begin{pmatrix}1&0\\0&1\\0&0\end{pmatrix},
\qquad R=\begin{pmatrix}1&1\\0&2\end{pmatrix},
\qquad V=QR .
$$
直接得 $V^\mathsf TV=\begin{pmatrix}1&1\\1&5\end{pmatrix}$。Cholesky 的上三角构造给第一对角一、右上元素一，第二平方枢轴为 $5-1=4$，故正对角取二。结果正是上述 $R$，并且 $R^\mathsf TR=V^\mathsf TV$，验证两种分解的三角因子一致。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**62.5** 首枢轴为零，第一行列均为零，于是按规范规则第一列全部设为零，只需分解右下块
$$
B=\begin{pmatrix}4&2\\2&1\end{pmatrix}.
$$
在该块的第一步枢轴为四，所以第一列为 $(2,1)^\mathsf T$。余下 Schur 补为 $1-2^2/4=0$，故最后一个对角值为零，没有需要继续计算的下方元素。于是得到
$$
L=\begin{pmatrix}0&0&0\\0&2&0\\0&1&0\end{pmatrix}.
$$
第一列和第三列的对角元素为零，且相应整列为零，满足规范条件。直接乘法得
$$
LL^\mathsf T=\begin{pmatrix}0&0&0\\0&4&2\\0&2&1\end{pmatrix}=A,
$$
也同时验证了 $A$ 半正定（它是一个矩阵的 Gram 型乘积）。第二列的对角为二，整个因子在规范零列约定下唯一。

</div>

## 第六十三章

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**63.1** 加权法方程中的系数和右端分别为
$$
A^\mathsf TWA=1+2+1=4,\qquad
A^\mathsf TWb=1\cdot0+2\cdot1+1\cdot5=7 .
$$
故唯一参数 $x_*=7/4$；唯一性也来自 $A$ 满列秩。加权残差平方范数为
$$
\|Ax_*-b\|_W^2
=\left(\frac74\right)^2
+2\left(\frac34\right)^2
+\left(-\frac{13}{4}\right)^2
=\frac{49+18+169}{16}=\frac{59}{4}.
$$
为了核对，取残差 $b-Ax_*=(-7/4,-3/4,13/4)^\mathsf T$，其与向量 $A$ 的 $W$ 内积为 $-7/4-6/4+13/4=0$，满足定理 63.1 的度量正交条件，因此上述参数确为全局最优。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**63.2** $A$ 满列秩，而且 $A^\mathsf TWA=5$，故
$$
P_W=A(A^\mathsf TWA)^{-1}A^\mathsf TW
=\frac15\begin{pmatrix}1&4\\1&4\end{pmatrix}.
$$
直接计算得
$$
P_W^2=\frac1{25}\begin{pmatrix}5&20\\5&20\end{pmatrix}=P_W,
\quad P_W^\mathsf TW=WP_W
=\frac15\begin{pmatrix}1&4\\4&16\end{pmatrix}.
$$
所以它在 $W$ 内积中是自伴随的幂等投影，其像为 $\operatorname{span}((1,1)^\mathsf T)$。但普通转置 $P_W^\mathsf T=\frac15\begin{pmatrix}1&1\\4&4\end{pmatrix}$ 不等于 $P_W$，所以它不是 Euclidean 正交投影。事实上对应的普通正交投影为 $\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}$，二者的差异来自加权数据度量。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**63.3** 方程的核为 $\operatorname{span}((1,-1)^\mathsf T)$。$G$ 范数最短的可行解必须在 $G$ 内积中与这个核方向正交，因此满足 $x_1-3x_2=0$，同时还要满足 $x_1+x_2=2$。解得
$$
x_*=(3/2,1/2)^\mathsf T,\qquad
\|x_*\|_G^2=\frac94+3\frac14=3.
$$
任意其他解相差核方向，利用 $G$ 正交性可知它的平方范数比三严格更大，所以这是唯一最短解。普通 Euclidean 度量要求正交于同一核，即 $x_1-x_2=0$，得到最短解 $(1,1)^\mathsf T$。其 Euclidean 平方范数为二，小于 $x_*$ 的 Euclidean 平方范数 $5/2$；但它的 $G$ 平方范数为四，大于三。两种不同的最短选择分别对应不同参数度量，并不矛盾。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**63.4** 对任意 $u=(u_1,u_2)^\mathsf T$，有 $u^\mathsf TWu=(u_1+u_2)^2\ge0$，故 $W$ 半正定；由于它在非零向量 $(1,-1)^\mathsf T$ 上的二次型为零，所以不是正定。目标函数为
$$
(x-b)^\mathsf TW(x-b)=(x_1+x_2-5)^2.
$$
最小值为零，且恰在 $x_1+x_2=5$ 时取到，故全体最优解为 $(5-t,t)^\mathsf T$（$t\in\mathbb R$）。可取半正定平方根 $R=W/\sqrt2$，因为 $W^2=2W$，即 $R^\mathsf TR=W$。$A=I_2$ 给 $\ker(RA)=\ker R=\operatorname{span}((1,-1)^\mathsf T)$，它严格大于 $\ker A=\{0\}$。因而最优参数可沿该方向变化，原拟合 $Ax=x$ 也随之变化，但加权误差保持零，解释了非唯一性。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**63.5** 选 $R_W=(2)$、$R_G=\operatorname{diag}(1,2)$。变换后
$$
B=R_WAR_G^{-1}=(2\ \ 2),\qquad d=R_Wb=6.
$$
非零行向量的伪逆是其转置除以长度平方，故 $B^+=(1/4,1/4)^\mathsf T$。于是变换变量的最小范数解是 $y_*=B^+d=(3/2,3/2)^\mathsf T$，还原
$$
x_*=R_G^{-1}y_*=(3/2,3/4)^\mathsf T.
$$
直接核对 $Ax_*=3/2+2(3/4)=3$，所以拟合精确且达到第一层最小值零。核方向是 $(-2,1)^\mathsf T$，其与 $x_*$ 的 $G$ 内积为 $-2(3/2)+4(3/4)=0$。因此该参数也满足第二层的度量正交条件，是唯一的 $G$ 范数最短最优解。

</div>

## 第六十四章

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**64.1** 约束为 $x_1+x_2=2$。取可行点 $(1,1)^\mathsf T$，核方向为 $(1,-1)^\mathsf T$，所以所有可行点均可唯一写为
$$
x=(1+t,1-t)^\mathsf T,\qquad t\in\mathbb R.
$$
代入目标函数（包括所设 $1/2$ 系数），
$$
\phi(x)=\tfrac12((t-2)^2+t^2)=(t-1)^2+1.
$$
因此唯一最优自由参数为 $t=1$，对应 $x_*=(2,0)^\mathsf T$，目标最小值为一。也可由唯一性判据检验：$A=I_2$ 的核为零，故它与任意 $\ker C$ 的交也只能为零，所以可行的最小二乘解唯一。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**64.2** 这里 $H=A^\mathsf TWA=I_2$，$h=b=(3,1)^\mathsf T$。KKT 方程组为
$$
\begin{pmatrix}1&0&1\\0&1&1\\1&1&0\end{pmatrix}
\begin{pmatrix}x_1\\x_2\\\lambda\end{pmatrix}
=\begin{pmatrix}3\\1\\2\end{pmatrix}.
$$
从前两个方程得到 $x_1=3-\lambda,x_2=1-\lambda$。代入第三个方程，得 $4-2\lambda=2$，故 $\lambda=1$、$x=(2,0)^\mathsf T$，和零空间法一致。又 $C=(1\ \ 1)$ 满行秩，$A=I_2$ 的核为零，故 $\ker A\cap\ker C=\{0\}$。根据定理 64.3，块矩阵可逆；直接计算其行列式为负二，也核对了这一点。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**64.3** 可行条件为 $x_2=3$，目标为 $\frac12(x_1-2)^2$，所以全部最优参数为 $(2,3,t)^\mathsf T$（$t\in\mathbb R$）。此时 $H=\operatorname{diag}(1,0,0)$、$h=(2,0,0)^\mathsf T$，第一乘子方程变成 $(2,\lambda,0)^\mathsf T=(2,0,0)^\mathsf T$，故乘子唯一为零。另一方面，
$$
\ker A=\operatorname{span}(e_2,e_3),\qquad
\ker C=\operatorname{span}(e_1,e_3),
$$
所以交为 $\operatorname{span}(e_3)$，包含非零向量。虽然 $C$ 满行秩，但定理 64.3 的第二条件缺失，故 KKT 矩阵奇异；例如 $(e_3,0)^\mathsf T$ 属于它的核。乘子可以唯一而参数并不唯一，这是两者的区别。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**64.4** 两条约束实质都要求 $x_1=1$，故可行点为 $(1,t)^\mathsf T$。目标函数为 $(1+t^2)/2$，在 $t=0$ 时唯一最小，所以 $x_*=(1,0)^\mathsf T$。由于 $H=I_2$、$h=0$，第一乘子方程要求
$$
(1,0)^\mathsf T+
\begin{pmatrix}1&2\\0&0\end{pmatrix}
\begin{pmatrix}\lambda_1\\\lambda_2\end{pmatrix}=0,
$$
等价于 $\lambda_1+2\lambda_2=-1$。因此全体乘子可写成
$$
(\lambda_1,\lambda_2)^\mathsf T=(-1-2t,t)^\mathsf T,\qquad t\in\mathbb R.
$$
$A$ 可逆使 $\ker A\cap\ker C$ 为零，保证最优参数唯一；但 $C$ 的两行线性相关，$\ker C^\mathsf T$ 非零，故乘子可沿其方向任意改变，不唯一。这里重复约束没有引入新的参数限制，只引入了乘子的自由度。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**64.5** 这里 $H=\operatorname{diag}(2,1)$、$h=(4,2)^\mathsf T$，故无约束解 $x_u=H^{-1}h=(2,2)^\mathsf T$。约束的 Schur 补及右端分别为
$$
S=CH^{-1}C^\mathsf T=1/2+1=3/2,\qquad Cx_u-d=4-1=3.
$$
因此 $\lambda=S^{-1}(Cx_u-d)=2$，再由公式
$$
x=x_u-H^{-1}C^\mathsf T\lambda=(2,2)^\mathsf T-(1,2)^\mathsf T=(1,0)^\mathsf T.
$$
约束核对为 $Cx=1=d$。第一乘子方程的左端为 $(2,0)^\mathsf T+(2,2)^\mathsf T=(4,2)^\mathsf T=h$，完全吻合。由于 $A$ 满列秩且 $C$ 满行秩，KKT 矩阵可逆，故这是唯一最优参数及乘子。

</div>

## 第六十五章

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**65.1** 对角矩阵的奇异值即对角元素的绝对值，此处分别为三与 $1/2$。因此
$$
\|A\|_2=3,\qquad A^{-1}=\operatorname{diag}(1/3,2),
\qquad \|A^{-1}\|_2=2.
$$
故 $\kappa_2(A)=3\cdot2=6$。对于 $-4A=\operatorname{diag}(-12,-2)$，最大、最小奇异值均放大四倍，分别为十二、二，所以其条件数为 $12/2=6$，与原矩阵相同。也可以直接利用 $\|-4A\|_2=4\|A\|_2$、$\|(-4A)^{-1}\|_2=\frac14\|A^{-1}\|_2$，乘积的比例因子相互抵消。统一改变矩阵的尺度并没有改变不同方向之间的相对伸缩比。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**65.2** 原解为 $x=A^{-1}b=(1,0)^\mathsf T$，右端扰动对应的解变化为
$$
\delta x=A^{-1}\delta b=(0,2\varepsilon)^\mathsf T.
$$
所以相对右端变化为 $\|\delta b\|_2/\|b\|_2=|\varepsilon|/3$，相对解变化为 $\|\delta x\|_2/\|x\|_2=2|\varepsilon|$。因 $\varepsilon\ne0$，相对放大比例为
$$
\frac{2|\varepsilon|}{|\varepsilon|/3}=6.
$$
上一题已求 $\kappa_2(A)=6$，因此式 (65.1) 恰取等。其原因是原解在最大奇异值对应的第一坐标方向，而右端扰动在最小奇异值对应的第二坐标方向，二者分别使证明中的两个范数界达到等号。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**65.3** 最大、最小奇异值分别为二及 $1/4$，故到不可逆矩阵的最近绝对距离由定理 65.4 为 $1/4$。相应的最小奇异值左右单位向量均可取 $e_2$，构造
$$
E=-\tfrac14 e_2e_2^\mathsf T
=\begin{pmatrix}0&0\\0&-1/4\end{pmatrix}.
$$
它秩一、二范数为 $1/4$，且 $A+E=\operatorname{diag}(2,0)$ 不可逆。相对距离为 $(1/4)/2=1/8=1/\kappa_2(A)$。若另有任意矩阵扰动 $F$ 使 $A+F$ 不可逆，则存在单位向量 $v$ 使 $Av=-Fv$，从而
$$
\|F\|_2\ge\|Fv\|_2=\|Av\|_2\ge1/4.
$$
故任何严格更小的扰动都不能破坏可逆性。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**65.4** 两列彼此正交，平方范数为四与一，因此
$$
A^\mathsf TA=\operatorname{diag}(4,1).
$$
其两个特征值的平方根即为 $A$ 的两个奇异值，分别为二、一，都严格正，故 $A$ 满列秩。于是 $\kappa_2(A)=2/1=2$。矩阵 $A^\mathsf TA$ 正定，对角元素为四与一，所以其奇异值同为四、一，条件数为四。于是
$$
\kappa_2(A^\mathsf TA)=4=2^2=\kappa_2(A)^2 .
$$
这里第三行的零并不导致列秩亏损，因为两列独立；满列秩条件只要求两个输入方向均没有被消去。计算也直接显示法方程将两个原伸缩系数平方，因而将相对伸缩比平方。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**65.5** 由于 $t>1$，两个矩阵的最大奇异值都为 $t$，最小奇异值都为 $1/t$，所以
$$
\kappa_2(A)=t^2,\qquad\kappa_2(B)=t^2.
$$
但直接相乘得到
$$
AB=\operatorname{diag}(t/t,t/t)=I_2,
$$
所以 $\kappa_2(AB)=1$。基本性质只给 $\kappa_2(AB)\le t^4$；上界与真实值的比例为 $t^4$，当 $t\to\infty$ 时无界。原因是一个矩阵在第一方向上放大并在第二方向上压缩，而另一个恰好相反，最终两个方向的原有尺度被恢复。故逐因子的最坏方向不一定在复合中叠加，条件数的乘积界不能无条件作为等式使用。

</div>

## 第六十六章

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

**66.1** 首先
$$
A^{-1}=\operatorname{diag}(1/2,1),\qquad
A^{-1}E=\operatorname{diag}(0,-1/4).
$$
所以 $\theta=\|A^{-1}E\|_2=1/4<1$。新矩阵 $A+E=\operatorname{diag}(2,3/4)$，其逆为 $\operatorname{diag}(1/2,4/3)$，故逆矩阵差为 $\operatorname{diag}(0,1/3)$，范数为 $1/3$。又 $\|A^{-1}\|_2=1$，定理 66.1 的两个界分别为
$$
\|(A+E)^{-1}\|_2\le\frac1{1-1/4}=\frac43,\qquad
\|(A+E)^{-1}-A^{-1}\|_2\le\frac{1/4}{1-1/4}=\frac13.
$$
实际两种范数均恰等于右侧，因此本题两个界都取到等号。扰动集中在原最小奇异值对应的第二坐标方向，使逆范数沿该方向放大。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

**66.2** 原解 $x=(1,1)^\mathsf T$。新矩阵与右端为 $\operatorname{diag}(2,11/10)$、$(2,6/5)^\mathsf T$，故新解为 $(1,12/11)^\mathsf T$，其变化 $\delta x=(0,1/11)^\mathsf T$。相对误差为 $1/(11\sqrt2)$。另一方面，
$$
\kappa_2(A)=2,\quad
\varepsilon_A=(1/10)/2=1/20,\quad
\varepsilon_b=(1/5)/\sqrt5=1/(5\sqrt5).
$$
所以 $\kappa_2(A)\varepsilon_A=1/10<1$，可以应用定理 66.2，得到上界
$$
\frac{2}{1-1/10}\left(\frac1{20}+\frac1{5\sqrt5}\right)
=\frac19+\frac4{9\sqrt5}.
$$
实际相对误差 $1/(11\sqrt2)<1/11$，而该上界大于 $1/9>1/11$，故确实满足严格上界。这里矩阵变化与右端变化对输出有部分抵消，最坏情形的统一界无需捕捉这种具体抵消。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

**66.3** 真实解是 $x=(1,0)^\mathsf T$。近似解的残差和前向误差分别为
$$
r=(1,0)^\mathsf T-(1,2/100)^\mathsf T
=(0,-1/50)^\mathsf T,\qquad
x-\widehat x=(0,-2)^\mathsf T .
$$
由于 $\|b\|_2=\|x\|_2=1$，相对残差为 $\rho=1/50$，相对前向误差为 $\eta=2$。矩阵条件数为 $\kappa_2(A)=100$。因此 (66.3) 两侧为
$$
\frac{\rho}{\kappa_2(A)}=\frac1{5000}
\le2
\le100\cdot\frac1{50}=2 .
$$
上界恰取等，下界严格小于。残差集中在最小奇异值对应的位置，逆矩阵在该方向放大一百倍，因此虽然相对残差只有百分之二，相对解误差仍达到二。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

**66.4** 残差为 $r=b-A\widehat x=(1,0)^\mathsf T$，且 $\|\widehat x\|_2=\sqrt2$。由定理 66.5，
$$
\beta_A=\frac1{\sqrt2},\qquad
E_*=\frac{r\widehat x^\mathsf T}{\|\widehat x\|_2^2}
=\begin{pmatrix}1/2&1/2\\0&0\end{pmatrix}.
$$
这个矩阵的二范数为 $1/\sqrt2$（唯一非零行的长度），达到最小值。直接验证
$$
(A+E_*)\widehat x
=\begin{pmatrix}3/2&1/2\\0&1\end{pmatrix}
\begin{pmatrix}1\\1\end{pmatrix}
=\begin{pmatrix}2\\1\end{pmatrix}=b.
$$
对任意其他能满足方程的扰动 $E$，必有 $E\widehat x=r$，故 $\|E\|_2\ge\|r\|_2/\|\widehat x\|_2=1/\sqrt2$，从而确证不存在更小的绝对矩阵后向误差。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

**66.5** 真实解为 $(1,0)^\mathsf T$，而 $r=b-A\widehat x=(0,-1/10)^\mathsf T$。故 $\|r\|_2=1/10$、$\|\widehat x\|_2=\sqrt2$、$\|A\|_2=1$。仅改变矩阵时的相对后向误差为
$$
\frac{\beta_A}{\|A\|_2}=\frac{\|r\|_2}{\|\widehat x\|_2\|A\|_2}=\frac1{10\sqrt2}.
$$
仅改变右端时 $\delta b=-r=(0,1/10)^\mathsf T$，相对后向误差为 $\|\delta b\|_2/\|b\|_2=1/10$。相对前向误差则为 $\|x-\widehat x\|_2/\|x\|_2=1$。前两者的不同来自允许改动的对象与归一化尺度不同，第三者比较原问题真解与近似参数；由于矩阵条件数为十，较小的数据后向误差可放大成较大的解误差，三种量本来就不必相等。

</div>

## 第六十七章

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

**67.1** 实核由两个方程 $x+y=0,\ y+z=0$ 刻画，得到
$$
\ker T=\operatorname{span}_{\mathbb R}((1,-1,1)^\mathsf T).
$$
给任意 $(a,b)\in\mathbb R^2$，可取 $(a,0,b)$ 获得该输出，所以 $T$ 满射且实秩为二。复化映射为 $T_{\mathbb C}(z_1,z_2,z_3)=(z_1+z_2,z_2+z_3)$，相同方程现在允许复系数，核便是
$$
\ker T_{\mathbb C}=\operatorname{span}_{\mathbb C}((1,-1,1)^\mathsf T).
$$
同样对 $(a,b)\in\mathbb C^2$ 可取 $(a,0,b)$，证明复像为 $\mathbb C^2$，复秩也是二。可见实核、实像分别只发生标量扩张，核的复维数、像的复维数等于原来的实维数，恰与定理 67.1 相符。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

**67.2** 若 $z=(z_1,z_2,z_3)\in Z$，即 $z_1+z_2=0$，取共轭得 $\overline z_1+\overline z_2=0$，因此共轭向量也在 $Z$ 中，证得共轭不变。根据定理 67.2，原来的实子空间必须是
$$
U=Z\cap\mathbb R^3=\{(x,y,t)\in\mathbb R^3:x+y=0\}.
$$
任意该空间中的向量可写为 $x(1,-1,0)^\mathsf T+t(0,0,1)^\mathsf T$。这两个向量实线性独立（第一、第三坐标分别检测两个系数），故是一组实基，实维数为二。允许两个系数取复数后，恰得到 $Z$ 的所有向量，所以这两者确为复化关系，$Z$ 的复维数也为二。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

**67.3** 若 $(c,2ic)^\mathsf T$ 属于实平面，第一坐标迫使 $c$ 为实数，第二坐标的虚部则迫使 $c=0$，故 $Z\cap\mathbb R^2=\{0\}$。又生成向量的共轭 $(1,-2i)^\mathsf T$ 不能在 $Z$ 中：否则第一坐标强迫倍数为一，但第二坐标不同。因此 $Z$ 并不共轭不变。另一方面，
$$
\det\begin{pmatrix}1&1\\2i&-2i\end{pmatrix}=-4i\ne0.
$$
两条共轭直线的生成向量线性无关，故 $Z+J(Z)=\mathbb C^2$。这个和当然共轭不变，而它与实空间的交为 $\mathbb R^2$；按定理 67.2，所对应的原实空间恰为整个实平面。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

**67.4** 直接计算
$$
Tz=\begin{pmatrix}2+3i\\3-2i\end{pmatrix}
=(2+3i)\begin{pmatrix}1\\-i\end{pmatrix},
$$
所以特征值为 $2+3i$。实部与虚部分别为 $u=e_1$、$v=-e_2$。这两个实向量独立，张成整个实平面。在这组基下，计算 $T(u)=2u-3v$、$T(v)=3u+2v$，故限制矩阵为
$$
[T]_{(u,v)}=\begin{pmatrix}2&3\\-3&2\end{pmatrix}.
$$
它与命题 67.4 的公式 $\begin{pmatrix}a&b\\-b&a\end{pmatrix}$ 一致，其中 $a=2,b=3$。原标准基 $(e_1,e_2)$ 与此基只在第二个向量的符号上不同，故两种矩阵的非对角符号相反并不矛盾。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

**67.5** 特征多项式为 $(t-1)(t-2)^2$。对特征值一，方程 $(A-I)v=0$ 给第二、第三坐标均零，因此 $E_1=\operatorname{span}_{\mathbb R}(e_1)$。对特征值二，方程 $(A-2I)v=0$ 只有约束 $-x+y=0$，所以
$$
E_2=\operatorname{span}_{\mathbb R}((1,1,0)^\mathsf T,e_3).
$$
两空间的维数之和为三，且其和为直和（例如上述三个基向量形成的方阵行列式为一），故构成实特征基，$A$ 实可对角化。复化后这三个实向量仍构成复基，故复可对角化，特征值仍为一、二。由定理 67.5，这也核对了“复可对角化且全谱实数”与实可对角化的等价关系。

</div>

## 第六十八章

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

**68.1** 对 $z=x+iy$，
$$
(2+3i)z=(2x-3y)+i(3x+2y).
$$
所以在坐标 $(x,y)$ 下，实化矩阵为
$$
\mathcal R(2+3i)=\begin{pmatrix}2&-3\\3&2\end{pmatrix}.
$$
实行列式为 $2^2+3^2=13$，实迹为四。原复映射的复矩阵为一阶矩阵 $(2+3i)$，其复行列式、复迹均为 $2+3i$，故行列式模平方为十三，复迹实部的两倍为四。这与命题 68.3 的两个公式完全相同。这个例子还说明非实复标量在实化后同时包含伸缩与旋转方向，不是通常的实数倍矩阵。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

**68.2** 复矩阵的实部 $B=\operatorname{diag}(1,2)$，虚部 $D=\begin{pmatrix}0&1\\0&0\end{pmatrix}$，因此按指定坐标顺序有
$$
\mathcal R(A)=
\begin{pmatrix}
1&0&0&-1\\
0&2&0&0\\
0&1&1&0\\
0&0&0&2
\end{pmatrix}.
$$
原矩阵为上三角，复行列式为二、复迹为三。由命题 68.3，实行列式应为 $|2|^2=4$，实迹应为 $2\operatorname{Re}3=6$。直接看实化矩阵，对角元素之和为 $1+2+1+2=6$；沿第四行展开行列式得二乘以前三行列块的行列式二，故结果确为四。两个计算吻合。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

**68.3** 两种乘法次序给
$$
M J_1=\begin{pmatrix}1&-2\\4&-3\end{pmatrix},
\qquad J_1 M=\begin{pmatrix}-3&-4\\2&1\end{pmatrix}.
$$
两矩阵明显不同，所以 $M$ 不与复结构交换。根据命题 68.2，它不可能是任何复线性一维映射，也即某个复数乘法的实化。直接从块形式亦可判断：实化的一维复数乘法矩阵必须形如 $\begin{pmatrix}a&-b\\b&a\end{pmatrix}$，而本题的两个对角元素二、四不相等，非对角元素一、三也不是互为相反数。因此虽然它定义了一个合法的实线性映射，但不能把该作用简单描述为乘以某个固定复数。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

**68.4** 写原表达式为 $(2+i)x+(-1+3i)y$，代入 $x=(z+\overline z)/2$、$y=(z-\overline z)/(2i)$，得
$$
\begin{aligned}
T(z)&=\frac{2+i}{2}(z+\overline z)
+\frac{-1+3i}{2i}(z-\overline z)\\
&=(5/2+i)z-\tfrac12\overline z.
\end{aligned}
$$
第一项为复线性、第二项为共轭线性；由定理 68.4，这就是唯一分解。取 $z=1$，公式给 $(5/2+i)-1/2=2+i$，与原式中 $x=1,y=0$ 相同；取 $z=i$，给 $(5/2+i)i+i/2=-1+3i$，与 $x=0,y=1$ 相同。由于 $1,i$ 是 $\mathbb C$ 实化后的一组实基，两个表达式在这组基上相同也足以直接验证整个实线性映射相同。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

**68.5** 实部为 $\operatorname{diag}(1,0)$、虚部为 $\operatorname{diag}(0,1)$，从而
$$
\mathcal R(A)=\begin{pmatrix}
1&0&0&0\\
0&0&0&-1\\
0&0&1&0\\
0&1&0&0
\end{pmatrix}.
$$
其四列为带符号的不同标准基向量，标准正交，因此 $\mathcal R(A)^\mathsf T\mathcal R(A)=I_4$。复行列式 $\det A=i$，故实行列式为 $|i|^2=1$。也可看到它在第一、第三实方向上恒等，在第二、第四方向张成的二维平面上为四分之一圈旋转，故行列式为一。一般实化的特征多项式为 $\chi_A(t)\chi_{\overline A}(t)$。这里原矩阵谱为 $1,i$，共轭矩阵谱为 $1,-i$，所以实化后按代数重数计的复谱为 $1,1,i,-i$。

</div>

## 第六十九章

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

**69.1** 按节点顺序 $-1,1,3$ 和幂基 $1,t,t^2$，矩阵为
$$
M=\begin{pmatrix}1&-1&1\\1&1&1\\1&3&9\end{pmatrix}.
$$
Vandermonde 乘积公式给
$$
\det M=(1-(-1))(3-(-1))(3-1)=2\cdot4\cdot2=16.
$$
直接将第一行从第二、三行减去，所得后两行为 $(0,2,0),(0,4,8)$，展开也得行列式十六。若把最后节点改为一，则第二、三行完全相同，所以矩阵行列式为零；在乘积公式中也有一个差 $1-1=0$。这意味着重复评价同一个节点不能提供新的独立函数值约束，因此不再得到对二次以下多项式空间的可逆评价映射。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

**69.2** 三个 Lagrange 基为
$$
\ell_0(t)=\frac{(t-1)(t-2)}2,\quad
\ell_1(t)=-t(t-2),\quad
\ell_2(t)=\frac{t(t-1)}2.
$$
按指定数据 $(1,0,3)$ 组合，
$$
p(t)=\ell_0(t)+3\ell_2(t)
=\frac{t^2-3t+2+3t^2-3t}{2}
=2t^2-3t+1.
$$
直接代入得到 $p(0)=1$、$p(1)=2-3+1=0$、$p(2)=8-6+1=3$，三个数据都符合。由于节点正好为三个不同的数，且所得多项式次数不超过二，定理 69.1 得唯一性；若另一二次以下多项式也满足这些数据，它与此式的差会有三个不同的零点，必为零多项式。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

**69.3** 第一个节点给 $p_0(t)=1$。加入节点二时，
$$
a_1=\frac{5-p_0(2)}{2-0}=\frac4{2}=2,
\qquad p_1(t)=1+2t .
$$
再加入节点五，现有多项式给 $p_1(5)=11$，而 $N_2(t)=t(t-2)$ 在五处为十五，所以
$$
a_2=\frac{26-11}{5(5-2)}=1,\qquad
p_2(t)=1+2t+t(t-2)=1+t^2.
$$
全部 Newton 系数为 $1,2,1$。直接核对 $p_2(0)=1,p_2(2)=5,p_2(5)=26$。新增的 $t(t-2)$ 项在两个旧节点上恒为零，所以最后一次修正只改变新节点值，不破坏已经满足的两个条件。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

**69.4** 一阶差商为
$$
y[0,2]=\frac{5-1}{2-0}=2,\qquad
y[2,5]=\frac{26-5}{5-2}=7.
$$
二阶差商为
$$
y[0,2,5]=\frac{y[2,5]-y[0,2]}{5-0}=\frac{7-2}{5}=1.
$$
结合零阶数据 $y[0]=1$，Newton 系数由正文公式给 $a_0=1,a_1=2,a_2=1$。因此差商插值得
$$
p(t)=1+2t+t(t-2)=1+t^2.
$$
它逐项复现上一题用逐节点递推得到的系数，而不只得到相同节点值；这是因为差商递推实际上求出了低阶插值多项式的最高次系数，恰是新增加首一 Newton 项的系数。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

**69.5** 旧多项式在新节点给 $p_1(2)=5$，与指定值九相差四。为保持旧节点零、一的取值，新增项须使用 $N_2(t)=t(t-1)$。其在新节点二处取二，故新增系数为
$$
a_2=\frac{9-5}{2(2-1)}=2.
$$
于是最终插值为
$$
p_2(t)=p_1(t)+2t(t-1)=1+2t+2t^2-2t=1+2t^2.
$$
核对 $p_2(0)=1,p_2(1)=3,p_2(2)=9$。旧 Newton 系数仍为 $a_0=1,a_1=2$；只有新增系数 $a_2=2$ 需要计算。由于三节点互不相同，所得二次以下多项式唯一。

</div>

## 第七十章

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

**70.1** 写一般二次以下多项式为 $p(t)=a+bt+ct^2$。由 $p(0)=1$ 得 $a=1$，由 $p'(0)=2$ 得 $b=2$；代入 $p(1)=4$ 得 $1+2+c=4$，故 $c=1$。所以
$$
p(t)=1+2t+t^2.
$$
直接确认零处函数值一、导数二，且一点处函数值四。唯一性也可由定理 70.2 说明：在零处规定了重数二的两条评价，在一点处规定重数一的一条评价，共三条数据，故唯一确定次数不超过二的多项式。如果另有这样的解，两者的差必须同时被 $t^2$ 与 $t-1$ 整除，因而被三次多项式 $t^2(t-1)$ 整除，次数不超过二只能为零。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

**70.2** 两节点的 Lagrange 基为 $\ell_0=1-t,\ell_1=t$。按显式 Hermite 基，$H_0=(1+2t)(1-t)^2=1-3t^2+2t^3$，其他三个基多项式在本题组合中的系数都为零。因此唯一三次以下插值多项式为
$$
p(t)=H_0(t)=1-3t^2+2t^3,\qquad p'(t)=-6t+6t^2.
$$
代入两个节点得到 $p(0)=1,p'(0)=0,p(1)=1-3+2=0,p'(1)=-6+6=0$，四个数据均匹配。由两个不同节点各有重数二，共四条独立评价，定理 70.2 保证在三次以下范围中不存在另一个不同的满足者。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

**70.3** 总重数为三，使用幂基 $1,t,t^2$。按先零处值、再零处一阶导数、最后二处值的行顺序，归一化评价矩阵是
$$
M_H=\begin{pmatrix}1&0&0\\0&1&0\\1&2&4\end{pmatrix}.
$$
它是下三角矩阵，对角元素为一、一、四，所以行列式为四。合流 Vandermonde 公式也给
$$
\det M_H=(2-0)^{2\cdot1}=4.
$$
两者一致。第一组两行虽然来自同一个节点，却分别评价函数值与一阶导数，因而不重复；一阶导数阶乘 $1!=1$，所以本题用普通导数还是归一化导数都得到同一个行列式。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

**70.4** 两组节点之差为 $3-1=2$，重数之积为 $2\cdot3=6$。按节点分组、每组导数阶数递增的规定顺序，归一化合流行列式为
$$
(3-1)^{2\cdot3}=2^6=64.
$$
第一组的归一化阶乘为 $0!,1!$，均为一；第二组为 $0!,1!,2!$，乘积为二。因此将归一化评价全部改为普通导数评价时，每行按对应阶乘缩放，行列式总乘因子为
$$
(0!1!)(0!1!2!)=2,
$$
故未归一化行列式为 $64\cdot2=128$。正号依赖此处约定的节点及阶数顺序；若交换某些行，行列式的符号可改变。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

**70.5** 写 $p(t)=a_0+a_1t+a_2t^2+a_3t^2(t-1)$。前两个条件分别给 $a_0=1,a_1=1$，因为后两项在零处的函数值和一阶导数都为零。第三条件为 $p(1)=a_0+a_1+a_2=3$，得 $a_2=1$，第四项在一点处值为零。再求导，得到 $p'(1)=a_1+2a_2+a_3=4$（$t^2(t-1)$ 的导数在一点处为一），所以 $a_3=1$。四个系数均为一，展开得
$$
p(t)=1+t+t^2+t^2(t-1)=1+t+t^3.
$$
其导数为 $p'(t)=1+3t^2$，故 $p(0)=1,p'(0)=1,p(1)=3,p'(1)=4$，全体数据吻合。每次求新系数时后续基项都不影响此前数据，这正是重复节点 Newton 评价矩阵下三角性的具体体现。

</div>

## 第七十一章

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

**71.1** 由二项式公式，第一次差分为
$$
\Delta p(t)=(t+1)^3-t^3=3t^2+3t+1.
$$
再分别对其各项作差，得到
$$
\begin{aligned}
\Delta^2p(t)&=3(2t+1)+3=6t+6,\\
\Delta^3p(t)&=6,\\
\Delta^4p(t)&=0.
\end{aligned}
$$
从三次、二次、一次降到常数，非零多项式的次数逐次减少一，首项系数分别由一乘三、再乘二、再乘一，得到三、六、六。最终常数差分为零，完全符合 $\Delta$ 在 $\mathcal P_3$ 中的幂零性：第三次作用保留非零最高次项信息 $3!$，第四次作用必为零。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

**71.2** 常数一在第一次差分后消失，所以由上一题可知
$$
p(0)=1,\quad(\Delta p)(0)=1,\quad
(\Delta^2p)(0)=6,\quad(\Delta^3p)(0)=6.
$$
故 Newton 前向差分公式给
$$
p(t)=B_0(t)+B_1(t)+6B_2(t)+6B_3(t).
$$
展开右侧，
$$
1+t+3t(t-1)+t(t-1)(t-2)
=1+t+3t^2-3t+t^3-3t^2+2t=1+t^3.
$$
与原多项式一致。这里各系数不是普通幂基系数，而是二项式基系数，恰由相应阶的差分在零处的值给出。因为二项式多项式组成一组基，这一表示唯一。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

**71.3** 数据的一阶差分分别为 $6-2=4$、$14-6=8$，二阶差分为 $8-4=4$。故差分表第一列依次为二、四、四。节点从一开始、步长为二，所以令 $s=(t-1)/2$，插值式为
$$
p(t)=2+4B_1(s)+4B_2(s)
=2+4s+2s(s-1)=2+2s+2s^2.
$$
还原变量可写为 $p(t)=2+(t-1)+(t-1)^2/2$。逐点核对：$t=1$ 时 $s=0$、值为二；$t=3$ 时 $s=1$、值为六；$t=5$ 时 $s=2$、值为十四。这是次数不超过二的唯一插值多项式。等距改变量是必要的，因为原始节点的步长不是一。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

**71.4** 由定理 71.6，三阶差分在所有位置为零保证该序列来自唯一次数不超过二的多项式。对前三项构造差分表，一阶差分为 $4-2=2$ 与 $9-4=5$，二阶差分为 $5-2=3$。故对应多项式的二项式基坐标为
$$
p(t)=2+2B_1(t)+3B_2(t)=2+2t+\tfrac32t(t-1).
$$
所以对每个 $j\ge0$，
$$
a_j=2+2j+\tfrac32j(j-1).
$$
代入 $j=5$ 得 $a_5=2+10+30=42$。这一公式覆盖全部非负整数，不仅仅拟合前三项，因为题设还给出了后续每个下标的三阶差分均为零，保证这种多项式延拓与原无限序列一致。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

**71.5** 写 $p(t)=3B_1(t)+2B_0(t)$。由 $\Delta B_2=B_1$ 及 $\Delta B_1=B_0$，所需差分原函数为
$$
Q(t)=3B_2(t)+2B_1(t)=\tfrac32t(t-1)+2t.
$$
它满足 $Q(0)=0$，而
$$
Q(t+1)-Q(t)=\tfrac32\bigl((t+1)t-t(t-1)\bigr)+2=3t+2.
$$
故对非负整数 $N$ 望远镜求和得
$$
\sum_{j=0}^{N-1}(3j+2)=Q(N)-Q(0)
=\frac{3N(N-1)}2+2N=\frac{3N^2+N}{2}.
$$
在 $N=0$ 时公式给零，亦与空和约定一致。归一化条件 $Q(0)=0$ 排除了离散原函数所允许的任意附加常数。

</div>

## 第七十二章

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

**72.1** 首一常数多项式为 $p_0=1$。若 $p_1=t+c$，其与一正交要求 $1/2+c=0$，所以 $p_1=t-1/2$。令 $p_2=t^2+ut+v$，与 $1,t$ 正交给
$$
\frac13+\frac u2+v=0,\qquad
\frac14+\frac u3+\frac v2=0.
$$
解得 $u=-1,v=1/6$，故 $p_2=t^2-t+1/6$。代回两式核对：
$$
\int_0^1p_2(t)\,dt=\frac13-\frac12+\frac16=0,\qquad
\int_0^1tp_2(t)\,dt=\frac14-\frac13+\frac1{12}=0.
$$
由于 $1,t$ 生成全部次数小于二的多项式空间，$p_2$ 与所有低次多项式正交；再由首一性与定理 72.1，以上三者就是相应次数的唯一首一正交多项式。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

**72.2** 分别积分得
$$
h_0=\int_{-1}^1 1\,dt=2,\quad
h_1=\int_{-1}^1 t^2\,dt=\frac23,
$$
而
$$
h_2=\int_{-1}^1(t^2-\tfrac13)^2\,dt
=\frac25-\frac49+\frac29=\frac8{45}.
$$
因此 $\beta_1=h_1/h_0=1/3$，$\beta_2=h_2/h_1=4/15$，均严格为正。另一方面，$tp_1(t)^2=t^3$ 和 $tp_2(t)^2=t(t^2-1/3)^2$ 都是奇函数，在对称区间 $[-1,1]$ 上积分为零。于是 $\alpha_1=\alpha_2=0$。同理由于 $t p_0(t)^2=t$ 为奇函数，$\alpha_0=0$。这些系数共同描述了前三个首一正交多项式与乘以 $t$ 的作用之间的关系。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

**72.3** 由上一题 $\alpha_2=0,\beta_2=4/15$，三项递推给
$$
p_3(t)=t p_2(t)-\frac4{15}p_1(t)
=t(t^2-\tfrac13)-\frac4{15}t
=t^3-\frac35t .
$$
因式分解为 $p_3(t)=t(t^2-3/5)$，所以其全部零点为
$$
0,\quad-\sqrt{3/5},\quad\sqrt{3/5}.
$$
它们两两不同，且由于 $0<3/5<1$，三个点都在开区间 $(-1,1)$ 内。三个不同的根分别来自一次因子且次数恰为三，故每个根的重数都为一。由此该具体三次多项式完全符合定理 72.4 所断言的根的位置与单性。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

**72.4** 对权一和区间 $[0,1]$，有 $\mu_j=\int_0^1t^j\,dt=1/(j+1)$。故从零阶到四阶依次为
$$
1,\quad\tfrac12,\quad\tfrac13,\quad\tfrac14,\quad\tfrac15.
$$
写 $p_2(t)=t^2+c_1t+c_0$。由矩方程 (72.1)，
$$
\begin{pmatrix}1&1/2\\1/2&1/3\end{pmatrix}
\begin{pmatrix}c_0\\c_1\end{pmatrix}
=-\begin{pmatrix}1/3\\1/4\end{pmatrix}.
$$
系数矩阵的行列式为 $1/3-1/4=1/12>0$，所以可逆。第一行得 $c_0=-1/3-c_1/2$，代入第二行得到 $c_1/12=-1/12$，故 $c_1=-1$、$c_0=1/6$。所得 $p_2(t)=t^2-t+1/6$ 与题 72.1 的直接正交构造完全一致。这一解法把积分正交条件表示为一个正定 Gram 线性系统。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

**72.5** 题 72.2 中 $\beta_1=1/3,\alpha_1=0$；又 $\alpha_0=\langle t p_0,p_0\rangle/h_0=\int_{-1}^1t\,dt/2=0$。所以二阶三对角矩阵为
$$
J_2=\begin{pmatrix}0&1/\sqrt3\\1/\sqrt3&0\end{pmatrix}.
$$
其特征多项式是
$$
\det(tI_2-J_2)
=\det\begin{pmatrix}t&-1/\sqrt3\\-1/\sqrt3&t\end{pmatrix}
=t^2-\frac13.
$$
这正是 $p_2(t)$，与命题 72.5 一致。其两个特征值（也即 $p_2$ 的两个零点）为 $\pm1/\sqrt3$，都在 $(-1,1)$ 内且不同。该例表明，正交多项式可以从积分内积的三项递推转换成实对称三对角矩阵的特征多项式。

</div>

## 第七十三章

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

**73.1** 解。 首一一次正交多项式写成 $p_1(t)=t-x$。和常数正交意味着 $0=\int_0^1(t-x)\,dt=1/2-x$，故节点 $x=1/2$。唯一 Lagrange 基为 $1$，其积分即权重 $1$。因此
$$
Q(1)=1=I(1),\qquad Q(t)=\tfrac12=I(t).
$$
由于线性性，这验证了全部一次及以下多项式。对 $t^2$，实际积分为 $1/3$，节点代入给 $Q(t^2)=1/4$，所以按实际值减求积值的约定，误差为
$$
I(t^2)-Q(t^2)=\tfrac13-\tfrac14=\tfrac1{12}.
$$
这也验证一点公式不可能精确到二次。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

**73.2** 解。 令 $s=1/\sqrt3$。由 $p_2$ 的根，节点是 $-s,s$。对应 Lagrange 基为 $(s-t)/(2s),(s+t)/(2s)$，各自的积分均为 $1$，因为区间关于原点对称、$t$ 的积分为零。于是
$$
Q(1)=2,\quad Q(t)=0,\quad Q(t^2)=2s^2=\tfrac23,\quad Q(t^3)=0.
$$
实际积分分别为 $2,0,2/3,0$，奇次项由对称性积分为零，二次项直接求原函数 $t^3/3$。因此每个基单项式都精确，线性组合后全部 $\mathcal P_3$ 精确。此时两个权重为正，该二点公式满足高斯求积的构造条件。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

**73.3** 解。 二点公式在 $\pm1/\sqrt3$ 取值，故 $Q(t^4)=2/9$；直接积分给 $I(t^4)=2/5$。误差 $8/45$ 非零。另一方面在两个节点上 $p_2=0$，故 $Q(p_2^2)=0$，而
$$
I(p_2^2)=I(t^4-\tfrac23t^2+\tfrac19)
=\tfrac25-\tfrac23\cdot\tfrac23+\tfrac29
=\tfrac8{45}.
$$
二者误差确实相同，因为 $p_2^2-t^4$ 的次数仅为二，公式对这一差多项式精确。平方多项式 $p_2^2$ 也直接揭示了最优次数限制：在所有节点消失却有严格正的真实积分。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

**73.4** 解。 记不同候选节点为 $y_1,\ldots,y_n$，构造首一多项式 $g(t)=\prod_{i=1}^n(t-y_i)$。对每个次数至多 $n-1$ 的 $q$，$gq$ 的次数至多 $2n-1$，所以
$$
I(gq)=Q(gq)=\sum_{i=1}^n\omega_i g(y_i)q(y_i)=0.
$$
这证明 $g$ 和所有低次多项式正交。由于首一正交多项式 $p_n$ 有相同次数和正交条件，$g-p_n$ 是低次多项式。将其代入两者的正交条件相减得 $I((g-p_n)^2)=0$；严格正权和连续性迫使 $g-p_n=0$。于是候选节点只能是 $p_n$ 的互异根。每个节点的 Lagrange 基次数至多 $n-1$，应用公式精确性得该基的积分一定等于相应权重。这样节点集合和权重全部确定，唯一剩余自由仅是求和次序。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

**73.5** 解。 在 $[-1,1]$ 上有 $t^2-t^4=u-u^2$，其中 $u=t^2\in[0,1]$。配方
$$
u-u^2=\tfrac14-(u-\tfrac12)^2
$$
表明最大值为 $1/4$，在 $t=\pm1/\sqrt2$ 取得。故 $\|f-p\|_\infty=1/4$。二点公式对 $p=t^2$ 精确，权重之和 $M=2$，所以
$$
|I(f)-Q(f)|\le2M\|f-p\|_\infty=4\cdot\tfrac14=1.
$$
实际误差由直接计算为 $8/45$，严格小于这个上界。该上界没有使用 $t^4$ 的确切积分，只利用了与一个已知能精确积分的多项式的最大距离；因此它是普适的控制方式，而不是本例中的锐等式。

</div>

## 第七十四章

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

**74.1** 解。 在给定区间上，$1,t$ 正交且范数平方分别为 $2,2/3$；$f=t^2$ 与它们的内积分别为 $2/3,0$。按正交展开，投影是常数 $1/3$。残差正交性也可直接检查：
$$
\int_{-1}^1(t^2-\tfrac13)\,dt=0,\qquad
\int_{-1}^1(t^2-\tfrac13)t\,dt=0,
$$
第二式的被积函数为奇函数。由勾股分解这是唯一最优多项式，平方误差为
$$
\int_{-1}^1(t^4-\tfrac23t^2+\tfrac19)\,dt
=\tfrac25-\tfrac49+\tfrac29=\tfrac8{45}.
$$

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

**74.2** 解。 函数 $t^3$ 与 $1$ 的内积为零，与 $t$ 的内积为 $2/5$，所以线性投影为
$$
P_1(t^3)=\frac{2/5}{2/3}t=\tfrac35t.
$$
由残差和投影正交，
$$
E_1(t^3)=I(t^6)-\left\|\tfrac35t\right\|_w^2
=\tfrac27-\tfrac9{25}\cdot\tfrac23=\tfrac8{175}.
$$
从 $\mathcal P_1$ 扩展到 $\mathcal P_2$ 时新增正交方向 $p_2=t^2-1/3$。因为 $t^3p_2$ 是奇函数，其积分为零，故新增系数为零。由 (74.5)，误差没有下降，仍为 $8/175$，且投影多项式仍是 $3t/5$。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

**74.3** 解。 以 $1,t$ 为基，$G_{ij}=\int_0^1t^{i+j}\,dt$，右端为 $\int_0^1t^{2+i}\,dt$。写出方程
$$
\begin{pmatrix}1&1/2\\1/2&1/3\end{pmatrix}
\binom{c_0}{c_1}=\binom{1/3}{1/4}.
$$
第二个方程减去第一个方程的一半得 $c_1/12=1/12$，所以 $c_1=1$、$c_0=-1/6$。投影为 $q=t-1/6$。由于正规方程已给出正交性且 Gram 矩阵正定，此解唯一。残差平方积分为
$$
\int_0^1(t^2-t+\tfrac16)^2\,dt
=\tfrac15-\tfrac12+\tfrac49-\tfrac16+\tfrac1{36}
=\tfrac1{180}.
$$

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

**74.4** 解。 设一次多项式为 $a+bt$。对三点求和形成矩阵
$$
A^\top A=\begin{pmatrix}3&0\\0&2\end{pmatrix},\qquad
A^\top z=\binom10.
$$
故 $a=1/3,b=0$，最小平方误差为
$$
(0-\tfrac13)^2+(1-\tfrac13)^2+(0-\tfrac13)^2=\tfrac23.
$$
若允许二次多项式，$q=1-t^2$ 正好在 $-1,0,1$ 处取数据 $0,1,0$，故误差为零。两个模型的节点数均不少于基维数，因此评价矩阵都列满秩，所求多项式分别为唯一解。二次解的零误差并不说明其为某个连续函数的全区间积分投影，只表明三个数据点被准确插值。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

**74.5** 解。 对 $f=t^2,n=1,r=2$，有 $2n=2\le3$、$d+n=3\le3$，因此满足定理 74.3。两个节点为 $\pm1/\sqrt3$，数据都等于 $1/3$，权重均为 $1$。离散最小二乘的唯一线性解是常数 $1/3$，离散误差为零；它等于 74.1 的积分投影，但积分平方误差并不为零。继续取 $f=t^4,n=0$，两个节点的数据均为 $1/9$，因此离散最优常数是 $1/9$。积分最优常数则为
$$
\frac{I(t^4)}{I(1)}=\frac{2/5}{2}=\tfrac15.
$$
两者不同，因为新的 $d+n=4>3$，求积不再保证右端积分精确。这给出了次数条件失效后投影相容性确实可能失败的反例。

</div>

## 第七十五章

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

**75.1** 解。差号公式的分子积为 $(3-2)(0-1)=-1$，分母积为 $(2-0)(2-1)(3-0)(3-1)=12$，故行列式 $-1/12$。令 $Q=t(t-1)$，Lagrange 基 $L_1=3-t,L_2=t-2$；有 $Q(2)=2,Q(3)=6,Q'(0)=-1,Q'(1)=1$。所以逆矩阵的两行分别为
$$
(-6,12),\qquad(4,-6).
$$
于是
$$
C^{-1}=\begin{pmatrix}-6&12\\4&-6\end{pmatrix},\qquad
\begin{pmatrix}1/2&1\\1/3&1/2\end{pmatrix}
\begin{pmatrix}-6&12\\4&-6\end{pmatrix}
=\begin{pmatrix}1&0\\0&1\end{pmatrix}.
$$
直接乘法与插值推出的逆完全一致。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

**75.2** 解。令 $Q=t(t-1)$，并设 $P=Qf$，它是一次及以下多项式。给定两个数据转成 $P(2)=2\cdot5/2=5$、$P(3)=6\cdot4/3=8$。唯一插值结果为 $P=3t-1$。在极点 $0,1$ 处评价并除以对应 $Q'$，得到
$$
c_1=\frac{P(0)}{Q'(0)}=1,\qquad
c_2=\frac{P(1)}{Q'(1)}=2.
$$
故 $f=1/t+2/(t-1)$；代入 $2$ 得 $1/2+2=5/2$，代入 $3$ 得 $1/3+1=4/3$，满足要求。节点和极点分别互异，上一章的多项式插值唯一性也保证不存在其他系数组合。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

**75.3** 解。和号公式的分子为 $(2-1)(3-1)=2$，分母为 $(1+1)(1+3)(2+1)(2+3)=2\cdot4\cdot3\cdot5=120$，所以行列式 $1/60$。两组参数分别严格递增，故差因子都正；所有和因子又都正，正号随之确定。直接写矩阵
$$
A=\begin{pmatrix}1/2&1/4\\1/3&1/5\end{pmatrix}
$$
可计算 $\det A=1/10-1/12=1/60$。两种方法相符，亦说明和号约定中第二组参数的积写为 $z_\ell-z_j$，不能照搬差号公式中的反向差。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

**75.4** 解。矩阵为
$$
\begin{pmatrix}
1/2&1\\
1/3&1/2\\
1/4&1/3
\end{pmatrix}.
$$
前两行的子式为 $1/4-1/3=-1/12$；后两行子式为 $1/9-1/8=-1/72$。二者均非零，因此矩阵的两列线性无关，而列数只有二，得秩恰为二。还可从任意两行对应的节点和两极点仍然满足 Cauchy 行列式条件推出，这两项不可能为零。矩形矩阵不是可逆方阵，但它定义的线性映射从二维空间到三维空间是单射。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

**75.5** 解。节点重复导致矩阵
$$
C=\begin{pmatrix}1/2&1\\1/2&1\end{pmatrix}
$$
的两行相同且非零，秩为一。若右端是 $(1,1)^\top$，只有一个独立方程 $c_1/2+c_2=1$；所有解写为
$$
(c_1,c_2)=(2-2u,u),\qquad u\in\mathbb F.
$$
若右端换成 $(1,2)^\top$，两个方程左侧相同、右侧却不同，相减会推出 $0=1$，故无解。这表明重复节点破坏了普通取值的唯一性，有时还会使不同数据不相容；如果要表示同节点上的导数信息，就应使用下一章的多阶评价而不是把同一行照抄两次。

</div>

## 第七十六章

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

**76.1** 解。对 $y_1=0,m_1=1$，有 $Q_1=(t-1)^2$，所以 $c_{1,1}=P(0)/Q_1(0)=1$。对 $y_2=1,m_2=2$，$Q_2=t$，令 $g=P/t=2t+3+1/t$，则
$$
c_{2,2}=g(1)=6,\qquad c_{2,1}=g'(1)=2-1=1.
$$
故 $P/Q=1/t+1/(t-1)+6/(t-1)^2$。通分后右侧分子为
$$
(t-1)^2+t(t-1)+6t=2t^2+3t+1,
$$
与原式相同。三项属于已经证明线性无关的部分分式基，所以这一展开也是唯一的。

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

**76.2** 解。令 $P=(t-1)^2f$，则 $P(2)=5,P(3)=4\cdot2=8$。在次数低于二的空间，唯一解是 $P=3t-1$。因为 $y=1$ 是唯一指定极点且重数二，$Q_1=1$，式 (76.2) 给出
$$
c_{1,2}=P(1)=2,\qquad c_{1,1}=P'(1)=3.
$$
所以 $f=3/(t-1)+2/(t-1)^2$。代入 $2$ 得 $3+2=5$，代入 $3$ 得 $3/2+2/4=2$；每个节点都非极点。分子由两个不同点唯一确定，部分分式系数也唯一。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

**76.3** 解。因 $P=Qf$，有
$$
P(0)=4,\qquad P'(0)=Q'(0)f(0)+Q(0)f'(0)=-4+8=4.
$$
唯一一次及以下多项式为 $P=4+4t$，条件数等于维数二。用 (76.2) 得 $c_{1,2}=P(2)=12$、$c_{1,1}=P'(2)=4$。故
$$
f(t)=\frac4{t-2}+\frac{12}{(t-2)^2},\quad
f'(t)=-\frac4{(t-2)^2}-\frac{24}{(t-2)^3}.
$$
在 $0$ 代入第一式得 $-2+3=1$，代入导数得 $-1+3=2$，两条数据均成立。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

**76.4** 解。$Q=t(t-1)$，在 $t=2$ 有 $Q(2)=2,Q'(2)=3$，故
$$
P(2)=2,\qquad P'(2)=Q'(2)f(2)+Q(2)f'(2)=3.
$$
这确定 $P=3t-4$。两个简单极点的系数为 $P(0)/Q'(0)=4$ 和 $P(1)/Q'(1)=-1$，于是
$$
f(t)=\frac4t-\frac1{t-1},
\qquad f'(t)=-\frac4{t^2}+\frac1{(t-1)^2}.
$$
在 $2$ 处得到 $2-1=1$，导数 $-1+1=0$。普通节点 $2$ 与极点不同，导数条件转化是可逆的，所以两组数据确定唯一有理函数。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

**76.5** 解。将所有数据乘上相应的分母值 $Q(2)=2,Q(3)=6,Q(4)=12$，原数据变成 $P(2)=P(3)=P(4)=1$。常数多项式 $P=1$ 满足，且次数低于二。前两个互异节点已经唯一确定分子，故解为 $1/[t(t-1)]$。若第三值改为 $1/6$，则分子数据改成 $(1,1,2)$。前两个条件仍迫使一次及以下多项式为常数 $1$，第三个条件却要求 $P(4)=2$，矛盾。此时没有解。三个条件多于空间维数二，评价映射虽然单射，但不能保证对任意数据满射；该例具体区分了唯一性和存在性。

</div>

## 第七十七章

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

**77.1** 解。矩阵核为 $R=\operatorname{span}(e_3)$。若 $v=(x,y,z)$，与 $e_1+e_2$ 的配对为 $x-y$，与 $e_3$ 的配对总为零。因此
$$
U^\perp=\{(x,y,z):x=y\}
=\operatorname{span}(e_1+e_2,e_3)=U.
$$
限制型在 $U$ 上恒为零，故 $U\cap U^\perp=U$。公式 (77.1) 右端为 $3-2+1=2$，恰等于正交补维数。双重正交补仍为 $U$，且 $U+R=U$，所以也验证 (77.2)。正交补与 $U$ 完全相同而非互补；其交不为零、其和也不是整个 $\mathbb R^3$，所以无法得到所要求的正交直和。

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

**77.2** 解。与 $e_1$ 配对为零等价于第一坐标为零，故 $U^\perp=\operatorname{span}(e_2,e_3)$。再求正交补，只需要求第二坐标为零（与 $e_3$ 的配对自动为零），所以
$$
(U^\perp)^\perp=\operatorname{span}(e_1,e_3)=U+R.
$$
取列矩阵 $M=e_1$，有 $M^\top AM=1$，所以 (77.5) 给出 $P=\operatorname{diag}(1,0,0)$。其像是 $U$，核是 $U^\perp$，任意向量均唯一分成第一坐标部分和其余部分。虽然环境型的根空间非零，限制型矩阵仅是 $(1)$，非退化，正交直和条件仍成立。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

**77.3** 解。对 $v=(x,y,z)$，$b(v,e_1+e_2)=x-y$，故
$$
U^\perp=\operatorname{span}(e_1+e_2,e_3).
$$
两空间维数分别为 $1,2$，和确为 $3$，符合非退化环境中的 (77.1)。但 $U$ 本身包含于 $U^\perp$，因此交的维数为 $1$，二者之和实际维数是 $1+2-1=2$，绝非整个 $\mathbb R^3$。原因在于限制型在 $e_1+e_2$ 上的平方值为 $1-1=0$，所以是一维退化型；即使环境型非退化，仍不能忽略这一限制型条件。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

**77.4** 解。令 $M$ 的列为 $e_1+e_3,e_2$，得 $M^\top AM=\operatorname{diag}(2,-1)$。同时与两列正交意味着 $x+z=0,y=0$，所以 $U^\perp=\operatorname{span}(e_1-e_3)$。由式 (77.5) 或直接分解，
$$
P=\begin{pmatrix}
1/2&0&1/2\\0&1&0\\1/2&0&1/2
\end{pmatrix}.
$$
它把 $(x,y,z)$ 投成 $((x+z)/2,y,(x+z)/2)$，差的第一与第三坐标互为相反数，第二坐标为零，故确沿 $U^\perp$ 投影。限制型 $U$ 的惯性为 $(1,1,0)$，补空间的限制型矩阵为 $(2)$、惯性为 $(1,0,0)$，相加 $(2,1,0)$，正是环境型惯性。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

**77.5** 解。两条直线互异且生成整个平面，所以 $U+W=V,U\cap W=0$。在给定型下，与 $e_1$ 或 $e_1+e_2$ 配对均只取第一坐标，故 $U^\perp=W^\perp=\operatorname{span}(e_2)=R$。因此
$$
(U+W)^\perp=V^\perp=R=U^\perp\cap W^\perp.
$$
但
$$
(U\cap W)^\perp=0^\perp=V,\qquad
U^\perp+W^\perp=R.
$$
第二个比较得到严格包含。故和的正交补公式在退化型中依旧成立，而交的正交补公式不能直接从非退化情形推广；证明 (77.4) 用到的双重正交补等于原空间在此次环境里不成立。

</div>

## 第七十八章

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

**78.1** 解。取 $w=(1,0)$，则 $b(e,w)=1$ 且 $q(w)=1$，由 (78.1)
$$
f=w-\tfrac12 e=(1/2,-1/2).
$$
直接计算 $q(e)=1-1=0$、$q(f)=1/4-1/4=0$、$b(e,f)=1/2+1/2=1$。两向量线性无关，整个二维平面在 $(e,f)$ 基下的矩阵为
$$
\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
改基为 $(e+f)/\sqrt2,(e-f)/\sqrt2$ 后，矩阵成为 $\operatorname{diag}(1,-1)$，故惯性为 $(1,1,0)$。这同时说明任意一条迷向线可以成为双曲平面的一部分，而不能单独充当非退化正交块。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

**78.2** 解。设
$$
u_1=e_1+e_3,\quad v_1=(e_1-e_3)/2,\qquad
u_2=e_2+e_4,\quad v_2=(e_2-e_4)/2.
$$
每对内的两个平方值均为零，配对值均为 $1$；不同对彼此使用不相交的标准坐标，所以全部交叉配对为零。故 $H_j=\operatorname{span}(u_j,v_j)$（$j=1,2$）为互相正交的双曲平面。剩余空间为 $\operatorname{span}(e_5)$，限制型矩阵 $(-1)$，负定。全迷向空间 $\operatorname{span}(u_1,u_2)$ 维数二，达定理 78.1 的上界 $\min(2,3)=2$。由两块双曲平面加一负定方向，环境惯性也正好为 $(2,3,0)$。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

**78.3** 解。计算 $q(e)=1+4-5=0$、$b(e,w)=1$、$q(w)=1$。所以
$$
f=w-\tfrac12 e=(1/2,-1,-\sqrt5/2).
$$
此时 $q(f)=1/4+1-5/4=0$，且 $b(e,f)=1/2-2+5/2=1$。由双曲矩阵的惯性为 $(1,1,0)$，两向量张成一个非退化双曲平面。环境惯性 $(2,1,0)$ 减去平面的惯性得正交补惯性 $(1,0,0)$，即一个正定方向。还可直接检查 $(0,\sqrt5,2)$ 同时与 $e,f$ 正交，其平方值为 $5-4=1$，因补空间维数一，确实生成整个正交补。

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

**78.4** 解。矩阵的核为 $R=\operatorname{span}(e_3,e_4)$，维数二；商去根空间后剩余惯性为 $(1,1,0)$。向量 $u=e_1+e_2$ 平方值为零，而且 $R$ 中每个向量与全空间正交，故
$$
L=\operatorname{span}(u,e_3,e_4)
$$
是三维全迷向子空间。对任意全迷向子空间 $L'$，其商像在非退化二维商空间 $V/R$ 中的维数最多 $\min(1,1)=1$，其与根空间的交维数最多二。于是
$$
\dim L'=\dim\pi(L')+\dim(L'\cap R)\le1+2=3.
$$
所构造的 $L$ 达到上界，因而最大；不存在四维全迷向子空间。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

**78.5** 解。取 $u=e_1+e_3$、$v=e_2+e_4$、$w=e_2-e_4$。三个向量均迷向，且 $b(u,v)=b(u,w)=0$，所以
$$
L_+=\operatorname{span}(u,v),\qquad
L_-=\operatorname{span}(u,w)
$$
均全迷向，且维数二，等于 $\min(2,2)$，故均为最大维。若 $\alpha u+\beta v=\gamma u+\delta w$，比较第一坐标给 $\alpha=\gamma$，比较第二、第四坐标给 $\beta=\delta$ 与 $\beta=-\delta$，所以 $\beta=\delta=0$。因此交为 $\operatorname{span}(u)$，特别地二者不同。这个例子表明给定全迷向线可以有不唯一的最大扩张，定理 78.2 并没有断言扩张唯一。

</div>

## 第七十九章

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

**79.1** 解。由矩阵公式 $M_*=A^{-1}M^\top B$，而 $A^{-1}=A$，故
$$
M^\top B=\begin{pmatrix}1&3\\2&4\end{pmatrix}
\begin{pmatrix}2&0\\0&3\end{pmatrix}
=\begin{pmatrix}2&9\\4&12\end{pmatrix},
$$
再左乘 $A$ 得
$$
M_*=\begin{pmatrix}2&9\\-4&-12\end{pmatrix}.
$$
将 $A$ 左乘这最后一个矩阵确实得到第一行 $(2,9)$、第二行 $(4,12)$，即 $M^\top B$。因而对任意定义域向量 $v$ 和值域向量 $w$，$v^\top AM_*w=v^\top M^\top Bw$，验证了伴随关系；非退化性又保证这是唯一伴随。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

**79.2** 解。由 $M_*=A^{-1}M^\top A$ 得
$$
M_*=\begin{pmatrix}1&0\\-1&0\end{pmatrix}.
$$
原映射把 $(x,y)$ 送成 $(x+y,0)$，所以像为 $\operatorname{span}(e_1)$，核为 $\operatorname{span}((1,-1))$。伴随把 $(x,y)$ 送成 $(x,-x)$，所以像为 $\operatorname{span}((1,-1))$，核为 $\operatorname{span}(e_2)$。在 $A$ 下与 $e_1$ 正交恰是 $e_2$ 方向；与 $(1,-1)$ 正交恰要求 $x+y=0$，即这条迷向线自身。因此 $\ker M_*=(\operatorname{im}M)^\perp$、$\operatorname{im}M_*=(\ker M)^\perp$，另两式也由同一计算及非退化双重正交补公式验证。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

**79.3** 解。左乘 $A$ 得
$$
AM=\begin{pmatrix}1&1\\1&1\end{pmatrix},
$$
它对称，故 $M^\top A=AM$，所以算子自伴。直接乘法得 $M^2=0$，而 $M\ne0$。其特征多项式为 $t^2$，唯一实特征值 $0$；核为 $x+y=0$，对应特征空间只有一维。一个二维实空间内只有一个独立特征方向，不可能存在实特征基，所以不可对角化；即使扩张到复数，核仍只有一维，也不能对角化。这里伴随依据不定型 $A$ 而不是欧氏内积，因此不适用普通实对称矩阵的谱定理。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

**79.4** 解。左乘 $A$ 得
$$
AN=\begin{pmatrix}0&1\\1&0\end{pmatrix},
$$
所以 $AN$ 对称，依然有 $N^\top A=AN$。其特征多项式为
$$
\det(tI-N)=\det\begin{pmatrix}t&-1\\1&t\end{pmatrix}=t^2+1.
$$
它没有实根，故在实向量空间中没有实特征向量对应的特征值。普通欧氏谱定理要求算子相对于正定内积自伴，而这里 $A$ 的正负惯性各为一，非正定；$N$ 对欧氏内积而言恰好是反对称矩阵而非对称矩阵。结论的差异来自假设的差异，并不矛盾。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

**79.5** 解。取基列 $m=(1,0,1)^\top$，有 $m^\top Am=2$，故投影矩阵为
$$
P=m(1/2)m^\top A=
\begin{pmatrix}1/2&0&1/2\\0&0&0\\1/2&0&1/2\end{pmatrix}.
$$
作用把 $(x,y,z)$ 送成 $((x+z)/2,0,(x+z)/2)$，再次作用不变，故 $P^2=P$。像为 $\operatorname{span}(e_1+e_3)$，核为 $x+z=0$ 的平面，正是该直线的正交补。由于 $AP=P=P^\top A$，由 (79.3) 得成对型意义下的伴随等于 $P$。因此同时满足所有投影与自伴条件。

</div>

## 第八十章

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

**80.1** 解。因为 $q(e_1)=1,b((x,y),e_1)=x$，(80.4) 给 $R_{e_1}(x,y)=(-x,y)$；因为 $q(e_2)=-1,b((x,y),e_2)=-y$，得到 $R_{e_2}(x,y)=(x,-y)$。矩阵分别为
$$
R_{e_1}=\operatorname{diag}(-1,1),\qquad
R_{e_2}=\operatorname{diag}(1,-1).
$$
二者都保持 $x^2-y^2$ 并且行列式各为 $-1$。复合是 $\operatorname{diag}(-1,-1)=-I$，无论先后次序都相同，行列式为 $+1$。这符合等距行列式随复合相乘的规律。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

**80.2** 解。法向量平方值为 $3$，配对为 $2x-y$，所以
$$
R_v(x,y)=(x,y)-\tfrac23(2x-y)(2,1),\qquad
R_v=\tfrac13\begin{pmatrix}-5&4\\-4&5\end{pmatrix}.
$$
令 $K=3R_v$，计算
$$
K^2=\begin{pmatrix}9&0\\0&9\end{pmatrix},\qquad
K^\top AK=\begin{pmatrix}9&0\\0&-9\end{pmatrix}.
$$
因此 $R_v^2=I$ 且 $R_v^\top AR_v=A$，验证了反射和等距性质。但 $R_ve_1=(-5/3,-4/3)$ 的欧氏长度平方为 $(25+16)/9=41/9$，不等于 $\|e_1\|_2^2=1$。故它不保持欧氏长度；保持的是指定不定型的平方值。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

**80.3** 解。$q(u)=1$，而 $q(w)=25/9-16/9=1$。差向量 $a=u-w=(-2/3,-4/3)$，平方值为 $4/9-16/9=-4/3\ne0$，所以可直接使用该法向量。配对 $b(u,a)=-2/3=q(a)/2$，故
$$
R_a(u)=u-2\frac{-2/3}{-4/3}a=u-a=w.
$$
若将法向量缩放为 $(1,2)$，反射不变。公式给矩阵
$$
R_a=\tfrac13\begin{pmatrix}5&-4\\4&-5\end{pmatrix},
$$
第一列就是 $(5/3,4/3)^\top$，再次验证映射要求。矩阵反射相对于不定型保持配对，且平方为恒等。

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

**80.4** 解。两个向量平方值均为 $1$；差向量 $(0,-1,-1)$ 的平方值为 $0+1-1=0$，所以若错误地用它作法向量，(80.4) 将出现零分母。取 $a'=u+w=(2,1,1)$，有 $q(a')=4$、$b(u,a')=2$。因此
$$
R_{a'}(u)=u-2\frac24a'=u-a'=-w.
$$
又 $q(w)=1,b(-w,w)=-1$，故
$$
R_w(-w)=-w-2\frac{-1}1w=w.
$$
两法向量都非迷向，所构造的两次反射都有定义且是等距，复合 $R_wR_{a'}$ 确将 $u$ 映入 $w$。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

**80.5** 解。$T$ 只是将第一、第三坐标取反，故保持 $x^2-y^2+z^2$；亦可直接计算 $T^\top AT=A$。关于 $e_1,e_3$ 的反射分别为
$$
R_{e_1}=\operatorname{diag}(-1,1,1),\qquad
R_{e_3}=\operatorname{diag}(1,1,-1),
$$
二者乘积就是 $T$，因此两个反射足够。另一方面 $\det T=+1$，而任意一个这种反射的行列式都是 $-1$，故不可能只用一个反射；零个反射的复合是恒等映射，但 $T\ne I$。综上至少需要两个反射，且已构造了恰好两个，所以本例的最少反射数为二。

</div>

## 第八十一章

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

**81.1** 解。因为 $n=4$，有 $\omega=i$、归一化因子 $1/2$。只有坐标 $j=0,1$ 不为零，故 $\hat x_k=(1+2i^{-k})/2$，依次代入四个索引得到
$$
\hat x=\tfrac12(3,1-2i,-1,1+2i)^\top.
$$
原向量长度平方为 $1^2+2^2=5$；变换后的平方长度为
$$
\|\hat x\|_2^2=\tfrac14(9+5+1+5)=5.
$$
两者相等，验证 Parseval 恒等式。这里若漏去 $1/2$ 会使变换后长度平方成为 $20$，恰多一个因子 $n=4$，并非所用的幺正约定。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

**81.2** 解。按向右移位定义，
$$
S=\begin{pmatrix}0&0&1\\1&0&0\\0&1&0\end{pmatrix},\qquad
Sx=(3,1,2)^\top.
$$
向量 $v^{(1)}=3^{-1/2}(1,\omega,\omega^2)^\top$ 经移位后为 $3^{-1/2}(\omega^2,1,\omega)^\top=\omega^{-1}v^{(1)}$，其中 $\omega^3=1$。频率索引 $k=1$ 时，
$$
(Fx)_1=3^{-1/2}(1+2\omega^{-1}+3\omega^{-2}),\quad
(FSx)_1=3^{-1/2}(3+\omega^{-1}+2\omega^{-2}).
$$
由于 $\omega^{-3}=1$，后式恰等于 $\omega^{-1}(Fx)_1$。这逐坐标验证了移位在 Fourier 基下变成乘以相应单位根。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

**81.3** 解。特征值为 $\lambda_k=2+i^{-k}+i^{-3k}$，分别得到
$$
\lambda_0=4,\qquad\lambda_1=2,\qquad\lambda_2=0,\qquad\lambda_3=2.
$$
因此秩为三，行列式为 $4\cdot2\cdot0\cdot2=0$，核为频率索引 $2$ 的特征空间 $\operatorname{span}((1,-1,1,-1)^\top)$。设该向量为 $v$，则 $Sv=-v$，又 $S^3v=-v$，所以
$$
C(a)v=(2I+S+S^3)v=2v-v-v=0.
$$
这独立核对了一个非零核向量。由于其他三个特征值都非零，核没有额外方向。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

**81.4** 解。$C(a)=2I+S$ 的特征值为 $2+\omega^{-k}$，因单位根绝对值为 $1$，不能等于 $-2$，故全部非零。因此逆必为循环矩阵。令逆的第一列为 $b=(b_0,b_1,b_2)$，要求循环乘积系数为 $(1,0,0)$，即
$$
2b_0+b_2=1,\qquad b_0+2b_1=0,\qquad b_1+2b_2=0.
$$
解得 $b_0=4/9,b_1=-2/9,b_2=1/9$。直接使用 $S^3=I$，
$$
(2I+S)(4I-2S+S^2)/9
=(8I+S^3)/9=I.
$$
由于两因子均为 $S$ 的多项式、彼此交换，另一侧乘法也为恒等。所以所得矩阵就是两侧逆。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

**81.5** 解。系数满足 $a_1=a_3=2$，其余两个索引各自是模四负号的不动点，因此矩阵实对称。对 $k=0,1,2,3$ 计算
$$
\lambda_k=1+2i^{-k}+3i^{-2k}+2i^{-3k},
$$
分别为 $8,-2,0,-2$。存在负特征值 $-2$，故不是半正定矩阵；存在零特征值 $0$，故不可逆。具体地，$\lambda_2=0$ 去掉一个频率方向，秩为三；而频率一与三对应的负谱方向表明，即使所有矩阵元素都是非负实数，也不能用元素符号替代半正定性的谱条件。

</div>

## 第八十二章

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

**82.1** 解。普通多项式积为
$$
(1+2t+3t^2)(4+5t)=4+13t+22t^2+15t^3,
$$
所以普通卷积是 $(4,13,22,15)$。长度三循环卷积在 $t^3=1$ 的商环中计算，最高项 $15t^3$ 折回常数项，故余式为 $19+13t+22t^2$，向量为 $(19,13,22)$。长度四时乘积次数三，严格小于四，不需要折回；对应向量就是 $(4,13,22,15)$。此次混叠由普通卷积的第零项与第三项共同贡献到循环第零项，其他两个坐标未受影响。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

**82.2** 解。普通卷积多项式为 $(1-t)(1+t)=1-t^2$，对应 $(1,0,-1)$。在长度二的循环乘法中，$t^2$ 等于 $1$，故余式为零，直接用系数公式得到
$$
(a*_2x)_0=1\cdot1-1\cdot1=0,\qquad
(a*_2x)_1=1\cdot1-1\cdot1=0.
$$
两输入虽不为零，但它们在商环 $\mathbb C[t]/(t^2-1)$ 的乘积为零，因为其普通乘积是 $t^2-1$ 的负倍数。该商环因此具有零因子。取补零长度三时乘积次数二小于三，循环卷积即 $(1,0,-1)$，准确恢复普通卷积。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

**82.3** 解。给定系数形成矩阵和乘积
$$
T=\begin{pmatrix}2&4\\-1&2\\3&-1\end{pmatrix},\qquad
Tx=(10,3,1)^\top.
$$
选择 $N=4$，嵌入向量 $c=(2,-1,3,4)^\top$，补零输入为 $(1,2,0,0)^\top$。由循环卷积公式，输出第 $i$ 项为 $c_i+2c_{i-1\bmod4}$，所以整个输出为
$$
(2+8,\ -1+4,\ 3-2,\ 4+6)^\top=(10,3,1,10)^\top.
$$
前面三个分量恰等于 $Tx$，第四项并不属于原矩阵的输出，应当截掉而不是误作原问题的额外方程。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

**82.4** 解。三行两列矩阵的差索引范围是 $-1,0,1,2$，若用模三的循环矩阵，则 $-1\equiv2\pmod3$。所以循环系数的同一坐标 $c_2$ 必须同时代表 $t_{-1}$ 和 $t_2$。可从所要求的左上块的元素位置看出：第一行第二列要取 $c_{0-1\bmod3}=c_2$，第三行第一列要取 $c_{2-0\bmod3}=c_2$。但 82.3 给定 $t_{-1}=4$、$t_2=3$，两个值不同，故无法让该循环矩阵的同一坐标同时取二者。长度四时四个差索引模四互不重复，故上一题的正常嵌入不存在这一冲突。

</div>

<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

**82.5** 解。普通乘积为
$$
(1+t^3)(2+t^2)=2+t^2+2t^3+t^5.
$$
由于 $t^5\equiv t\pmod{t^4-1}$，余式为 $2+t+t^2+2t^3$。故长度四循环卷积为 $(2,1,1,2)$。两个多项式之差为 $t^5-t=t(t^4-1)$。任取满足 $\zeta^4=1$ 的四次单位根，代入此差得零，因此普通乘积与余式在该点的值相同。这也直接解释了 Fourier 特征值公式为何可通过对单位根的多项式评价来描述循环卷积：它只保留这些评价点上的数据，无法区分相差 $t^4-1$ 倍数的多项式。

</div>

## 第八十三章

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

**83.1** 解。$J_3(0)$ 把 $e_2$ 送到 $e_1$、$e_3$ 送到 $e_2$、$e_1$ 送到零。它从第零至第四次幂的秩依次为 $3,2,1,0,0$。标量块 $(2)$ 的各次幂都可逆，秩恒为一，所以整个矩阵的秩序列是
$$
4,3,2,1,1.
$$
第一次相邻相等发生在指数 $3$，因此 $k=3$。$A^3$ 在前三个坐标上为零，在第四个坐标乘以 $8$，于是稳定核为 $\operatorname{span}(e_1,e_2,e_3)$，稳定像为 $\operatorname{span}(e_4)$。两子空间直和为全空间，限制算子分别是三阶幂零块和可逆标量块。

</div>

<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

**83.2** 解。直接算出 $A^2=A$，且 $\operatorname{rank} I=2,\operatorname{rank} A=1$，故稳定指数恰为一。$A(x,y)=(x+y,0)$，所以
$$
K=\operatorname{span}((-1,1)),\qquad W=\operatorname{span}(e_1).
$$
二者的交仅为零，维数和为二。对每个 $(x,y)$，有唯一分解 $(x,y)=(x+y,0)+(-y,y)$，第一项属于 $W$、第二项属于 $K$。取第一项的映射就是 $A$ 本身，故稳定像投影 $E=A$。这也从 $A$ 在 $W$ 上为恒等、在 $K$ 上为零的限制性质直接推出。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

**83.3** 解。计算 $A^2=2A$，所以 $\operatorname{rank}A=\operatorname{rank} A^2=1$，而 $\operatorname{rank}I=2$，故 $k=1$。因为 $A(x,y)=(y,2y)$，稳定核 $K=\operatorname{span}(e_1)$，稳定像 $W=\operatorname{span}((1,2))$。在 $W$ 上，$A(1,2)=(2,4)=2(1,2)$，而 $A$ 在 $K$ 上消失。故
$$
E=A/2=\begin{pmatrix}0&1/2\\0&1\end{pmatrix}.
$$
它在 $W$ 上为恒等、在 $K$ 上为零，且 $E^2=A^2/4=A/2=E$，满足投影全部要求。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

**83.4** 解。由 $TA=AT$，反复相乘得 $TA^k=A^kT$。对于 $v\in K=\ker A^k$，$A^kTv=TA^kv=0$，所以 $Tv\in K$。对于 $w\in W=\operatorname{im} A^k$，写 $w=A^ku$，则 $Tw=A^kTu\in W$。于是对每个向量的唯一分解 $x=v+w$（$v\in K,w\in W$），有 $Tx=Tv+Tw$ 且两项仍分别落在对应空间内。因此
$$
ETx=Tw=TEx.
$$
这证明 $ET=TE$。也可以利用 $E$ 是 $A$ 的多项式得到同样结论；直接证明更清楚地揭示了所用的仅是两个稳定子空间的保持性。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

**83.5** 解。$J_2(0)$ 的平方为零，标量块始终可逆，故 $k=2$、$h(t)=t-3$。由
$$
\frac19t^2-\frac{t+3}{9}(t-3)=1
$$
可选 $u=1/9,v=-(t+3)/9$。于是 $E=A^2/9=\operatorname{diag}(0,0,1)$。第三坐标方向是稳定像，前两坐标构成稳定核，因此 $\operatorname{im} E=W,\ker E=K$。由于每个对角元为零或一，$E^2=E$，并且 $E$ 的限制在稳定像为恒等、在稳定核为零。故确实是沿稳定核到稳定像的投影。

</div>

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

**84.1** 解。幂零块指数三、标量块可逆，所以整体稳定指数 $k=3$。按定义
$$
D=A^D=0_3\oplus(1/2).
$$
乘积 $AD=DA=0_3\oplus(1)$，再计算 $DAD=0_3\oplus(1/2)=D$。最后 $A^4=0_3\oplus(16)$，所以
$$
A^4D=0_3\oplus(8)=A^3.
$$
正好满足 (84.1) 三式，因此由唯一性它就是 Drazin 逆。若将第三式的指数换成二，左侧 $A^3D$ 在幂零块上为零而 $A^2$ 的幂零块不为零，亦具体说明稳定指数三不可提前。

</div>

<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

**84.2** 解。$A^2=2A$ 且秩一，稳定指数为一。它在稳定像上相当于乘以 $2$，故逆操作在该直线上乘以 $1/2$；因为稳定像投影为 $A/2$，得到 $D=A/4$。直接验证
$$
AD=DA=A^2/4=A/2,\qquad
ADA=A^3/4=A,\qquad
DAD=A^3/16=A/4=D,
$$
这里连续利用 $A^2=2A$ 得 $A^3=4A$。因此 (84.3) 全部成立，它既是 Drazin 逆又是群逆。普通逆不存在，因为矩阵秩为一，不是二阶满秩方阵；群逆保留的是稳定像上的逆。

</div>

<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

**84.3** 解。由 $A^2=A$，稳定指数一；取 $D=A$ 有 $AD=DA=A$、$DAD=A^3=A=D$、$A^2D=A^3=A$，故 Drazin 逆为 $A$。取
$$
P=\tfrac12\begin{pmatrix}1&0\\1&0\end{pmatrix}.
$$
计算 $AP=\operatorname{diag}(1,0)$、$PA=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}$，两者均实对称，并有 $APA=A$、$PAP=P$。所以它满足四条 Penrose 等式，由伪逆唯一性 $P=A^+$。两矩阵首行、第二行都不同，因而不相等。Drazin 逆从斜投影 $A$ 的核与像分解出发，而欧氏伪逆还需要乘积为正交投影，二者目标不同。

</div>

<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

**84.4** 解。非零 $J_2(0)$ 有秩一、平方为零，秩序列为 $2,1,0,0,\ldots$，所以稳定指数为二。稳定像为零空间，稳定核是整个二维空间，因此 $D=0$，且 $AD=DA=0,DAD=0,A^3D=0=A^2$。若存在群逆 $G$，交换性 $AG=GA$ 和 $AGA=A$ 会给出
$$
A=A^2G=0G=0,
$$
与原算子非零矛盾。所以它没有群逆。此例也说明 Drazin 逆可对任意有限维矩阵构造，而群逆并非总存在，其额外限制正是秩从一次幂到二次幂已稳定。

</div>

<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

**84.5** 解。$A^2=\operatorname{diag}(0,0,9)$，稳定指数二，稳定像投影 $E=A^2/9=\operatorname{diag}(0,0,1)$。于是
$$
A+I-E=\begin{pmatrix}1&1&0\\0&1&0\\0&0&3\end{pmatrix},
\qquad
(A+I-E)^{-1}=\begin{pmatrix}1&-1&0\\0&1&0\\0&0&1/3\end{pmatrix}.
$$
公式 (84.2) 给 $D=(A+I-E)^{-1}E=\operatorname{diag}(0,0,1/3)$。稳定核为头两个坐标方向，投影 $E$ 使这部分消失，故 $D$ 在其上为零；稳定像为第三坐标方向，$D$ 在其上乘以 $1/3$，这正是原算子乘以 $3$ 的逆操作。故结果与 Fitting 分解下的定义一致。

</div>

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

**85.1** 解。$r=\sqrt{3^2+4^2}=5$，因此 $c=3/5,s=4/5$，所用矩阵为
$$
G=\frac15\begin{pmatrix}3&4\\-4&3\end{pmatrix}.
$$
矩阵相乘给 $G(3,4)^\top=(5,0)^\top$。两列分别具有长度一且内积为 $(3\cdot4-4\cdot3)/25=0$，所以 $G^\top G=I$。二阶行列式为 $(9+16)/25=1$，故这是一个行列式为正的正交变换而不是反射。它将指定的二维向量送到第一坐标正方向，并且保持整个平面的欧氏长度。

</div>

<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

**85.2** 解。取 85.1 中的 $G$ 左乘 $A$，计算
$$
R=GA=\begin{pmatrix}5&11/5\\0&2/5\end{pmatrix}.
$$
因 $G^{-1}=G^\top$，应令
$$
Q=G^\top=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix}.
$$
于是直接乘法给 $QR$ 的第一列为 $(3,4)^\top$，第二列为 $((33-8)/25,(44+6)/25)^\top=(1,2)^\top$，确有 $QR=A$。$G$ 是把原矩阵送向三角矩阵的左乘变换，$Q$ 则把三角矩阵送回原矩阵，因此应取逆而不是直接取 $G$。

</div>

<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

**85.3** 解。$\alpha=-5$，故 $v=x-\alpha e_1=(8,4)^\top$，$v^\top v=80$，由 (85.3)
$$
H=I-\frac2{80}\begin{pmatrix}64&32\\32&16\end{pmatrix}
=\tfrac15\begin{pmatrix}-3&-4\\-4&3\end{pmatrix}.
$$
乘到 $x$ 得第一项 $(-9-16)/5=-5$，第二项 $(-12+12)/5=0$，所以 $Hx=(-5,0)^\top$。同样计算矩阵平方，对角项为 $(9+16)/25=1$，非对角项为零，因此 $H^2=I$。这也符合反射在法向直线改变符号、在正交补保持不变的几何性质。

</div>

<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

**85.4** 解。先用第 1、2 行的 $G_{12}(3/5,4/5)$，得到
$$
G_{12}A=\begin{pmatrix}5&4\\0&3\\0&12\end{pmatrix}.
$$
第二列从第 2 行开始的分量为 $(3,12)$，其长度为 $3\sqrt{17}$，故选 $c=1/\sqrt{17},s=4/\sqrt{17}$，用 $G_{23}(c,s)$ 左乘得
$$
R=\begin{pmatrix}5&4\\0&3\sqrt{17}\\0&0\end{pmatrix}.
$$
第二次旋转只改变第 2、3 行，第一列这两行都为零，所以不破坏第一列的消元。最终 $R=G_{23}G_{12}A$，故 $Q=G_{12}^\top G_{23}^\top$，二者相乘仍正交，并有 $QR=A$。取 $Q$ 前两列可得到薄 QR 分解。

</div>

<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

**85.5** 解。第一列 $x=(1,2,2)^\top$ 的长度为 $3$。取 $\alpha=-3$，$v=(4,2,2)^\top$、$v^\top v=24$，故
$$
H=I-\tfrac1{12}vv^\top.
$$
由反射公式得 $Hx=-3e_1$；因第二列为 $2x$，它同时被送到 $-6e_1$。因此
$$
HA=\begin{pmatrix}-3&-6\\0&0\\0&0\end{pmatrix}.
$$
取 $Q_1$ 为 $H$ 的前两列、$R_1=\begin{pmatrix}-3&-6\\0&0\end{pmatrix}$，有 $H^\top=H^{-1}=H$，故 $Q_1^\top Q_1=I_2$ 且 $A=Q_1R_1$。由于第二列原本与第一列线性相关，$R_1$ 的第二行全为零、不可逆；然而定义薄 QR 分解只要求 $Q_1$ 列正交归一和 $R_1$ 上三角，并不要求 $R_1$ 可逆。

</div>

## 第八十六章

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

**86.1** 解。$I+K=\begin{pmatrix}1&-t\\t&1\end{pmatrix}$，行列式为 $1+t^2>0$。代入、乘积化简得
$$
Q=\frac1{1+t^2}\begin{pmatrix}1-t^2&2t\\-2t&1-t^2\end{pmatrix}.
$$
因 $(1-t^2)^2+4t^2=(1+t^2)^2$，两列的长度为一且互相正交，所以 $Q^\top Q=I$；行列式也等于该平方和除以 $(1+t^2)^2=1$。在 $t=1$ 时，
$$
Q=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
$$
它把标准第一坐标向量变成负第二坐标向量，即通常约定的顺时针九十度旋转（角度 $-\pi/2$）。

</div>

<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

**86.2** 解。由给定矩阵，
$$
I-Q=\frac15\begin{pmatrix}2&4\\-4&2\end{pmatrix},\quad
I+Q=\frac15\begin{pmatrix}8&-4\\4&8\end{pmatrix}.
$$
第二个矩阵可逆，故使用 (86.2) 得
$$
K=\begin{pmatrix}0&1/2\\-1/2&0\end{pmatrix}.
$$
它的转置恰为负自身。按照 86.1 的已推导公式，取其中参数 $t=-1/2$（与此 $K$ 的符号相符），得到
$$
\mathcal C(K)=\frac1{5/4}\begin{pmatrix}3/4&-1\\1&3/4\end{pmatrix}
=\begin{pmatrix}3/5&-4/5\\4/5&3/5\end{pmatrix}=Q.
$$
这验证逆公式与正向公式确实互逆。

</div>

<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

**86.3** 解。$Q^\top Q=I$，且 $\det Q=(-1)(-1)(1)=1$，所以 $Q\in SO(3)$。但 $I+Q=\operatorname{diag}(0,0,2)$ 不可逆，说明 $-1$ 是其特征值；由命题 86.3 不在 Cayley 变换像中。定义
$$
Q(t)=\begin{pmatrix}
\cos(\pi t)&-\sin(\pi t)&0\\
\sin(\pi t)&\cos(\pi t)&0\\
0&0&1
\end{pmatrix},
\quad 0\le t\le1,
$$
它始终正交且行列式一，$Q(0)=I,Q(1)=Q$。还可令 $K_j$ 的左上二维块为 $\begin{pmatrix}0&-j\\j&0\end{pmatrix}$、第三坐标及其交叉项均为零（$j=1,2,\ldots$）。由 86.1 的二维公式，$\mathcal C(K_j)$ 的左上块趋于 $-I_2$，第三对角元恒为 $1$，因此它们趋于 $Q$。这给出所需的连续路径和 Cayley 近似序列。

</div>

<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

**86.4** 解。若有连续路径 $P:[0,1]\to O(n)$，从 $J$ 到 $I$，则连续实值函数 $\det P(t)$ 在端点分别为 $-1$、$+1$，由介值定理必在某点取零。但正交矩阵的行列式只能是 $\pm1$，矛盾。反之若 $Q\in O(n)$ 且 $\det Q=-1$，令 $R=JQ$，则 $\det R=1$，故 $R\in SO(n)$。由定理 86.2，有连续路径 $R(t)$ 在 $SO(n)$ 内从 $R$ 连到 $I$。令 $P(t)=JR(t)$，则 $P$ 仍连续且正交，行列式恒为 $-1$；起点 $JR=Q$、终点 $J$。因此所有负行列式的矩阵确在同一条路径连通分支中，而不能在正交群内部连到恒等矩阵。

</div>

<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

**86.5** 解。设 $U=\ker(Q+I)$。正交性保证其欧氏正交补不变，且限制到 $U^\perp$ 的正交矩阵无 $-1$ 特征值，因此由命题 86.3 其行列式为一。故
$$
1=\det Q=(-1)^{\dim U}\det(Q|_{U^\perp})=(-1)^{\dim U}.
$$
维数必须是偶数，在三维中只能是零或二。恒等矩阵是零维情形，$\operatorname{diag}(-1,-1,1)$ 则是二维情形，说明无 $-1$ 特征值的集合不等于整个 $SO(3)$。若维数二，在其二维特征平面内把原来的角度 $\pi$ 改为 $\pi-\varepsilon$，保持正交补上算子不变，得到无 $-1$ 特征值的 $SO(3)$ 元素；当 $\varepsilon\to0$ 时趋于 $Q$。若维数零，$Q$ 已在该集合中。由此每个 $SO(3)$ 元素都在其闭包中。

</div>

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

**87.1** 解。单条目矩阵的奇异值是其绝对值，$|3+4i|=5$。取 $\eta=(2+i)/\sqrt5$，因为其模平方 $(4+1)/5=1$，所以 $(\eta)$ 是一阶酉矩阵。并且
$$
\eta^2=\frac{(2+i)^2}{5}=\frac{3+4i}{5}.
$$
因此
$$
(3+4i)=(\eta)(5)(\eta)^\top.
$$
这里普通转置在标量上不作共轭，故右侧是 $5\eta^2$，恰等于原标量；若错误地把第二个因子换成共轭转置，就会只得到实数 $5$。这样既验证了具体分解，也说明合同符号的含义。

</div>

<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

**87.2** 解。取 $U=\operatorname{diag}(i,1)$，它的两个对角元模均为一，故酉。取 $\Sigma=\operatorname{diag}(2,3)$，计算
$$
U\Sigma U^\top=\operatorname{diag}(2i^2,3)
=\operatorname{diag}(-2,3)=A.
$$
原实特征值为 $-2,3$，非负对角元则为 $2,3$，对应的是其奇异值：$AA^*=\operatorname{diag}(4,9)$。特征值的负号被通过在两个槽位同时使用 $i$ 而吸收；这恰说明 Takagi 分解不是酉相似对角化，后者不可能任意改变特征值符号。

</div>

<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

**87.3** 解。令
$$
u=(1,1)^\top/\sqrt2,\qquad v=i(1,-1)^\top/\sqrt2.
$$
两向量正交归一，故 $U=(u,v)$ 为酉矩阵。原矩阵对实向量 $(1,1)^\top,(1,-1)^\top$ 分别乘以 $2,-2$；由于 $v$ 带相位 $i$ 且取共轭会多出负号，$A\bar v=2v$，同样有 $A\bar u=2u$。也可直接核对
$$
2uu^\top+2vv^\top=
\begin{pmatrix}1&1\\1&1\end{pmatrix}
-\begin{pmatrix}1&-1\\-1&1\end{pmatrix}
=\begin{pmatrix}0&2\\2&0\end{pmatrix}.
$$
因此这就是具有非负对角元 $2,2$ 的 Takagi 分解。

</div>

<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

**87.4** 解。记 $r=(1,i)^\top$，则 $A=rr^\top$、$r^\top r=0$、$r^*r=2$。由于 $A\ne0$ 且列都由 $r$ 生成，秩为一。
$$
A^2=r(r^\top r)r^\top=0,\qquad
AA^*=2rr^*=2\begin{pmatrix}1&-i\\i&1\end{pmatrix}.
$$
后者在 $r$ 上作用为 $4r$，在其正交补上为零，特征值分别为 $4,0$，所以奇异值为 $2,0$。取 $u=r/\sqrt2,w=(1,-i)^\top/\sqrt2$，两向量正交归一。令 $U=(u,w)$，则 $U\operatorname{diag}(2,0)U^\top=2uu^\top=A$。尽管 $A^2=0$ 不允许普通相似对角化，但酉合同标准形依然存在。

</div>

<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

**87.5** 解。由于所设奇异空间复维数一，任意同空间的单位向量均为 $w=\eta u$，其中 $|\eta|=1$。若要求 $A\bar w=\sigma w$，利用反线性得
$$
A\bar w=\bar\eta A\bar u=\bar\eta\sigma u
=\sigma\eta u.
$$
因 $\sigma>0,u\ne0$，这等价于 $\bar\eta=\eta$。单位模的实数只有 $1,-1$，故恰有两种选择。若奇异值为零，则在相应的 $E_0$ 中 $T=A\circ\text{共轭}$ 恒为零；对任意单位模 $\eta$，$T(\eta u)=\bar\eta Tu=0$，所要求的等式自动满足。故零奇异空间的列相位不受前述正值限制。

</div>

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

**88.1** 解。令 $U=\operatorname{diag}(1,i)$，显然是酉矩阵。计算
$$
UH_3U^\top=
\begin{pmatrix}1&0\\0&i\end{pmatrix}
\begin{pmatrix}0&-3\\3&0\end{pmatrix}
\begin{pmatrix}1&0\\0&i\end{pmatrix}
=\begin{pmatrix}0&-3i\\3i&0\end{pmatrix}=A.
$$
又 $AA^*=9I$，所以奇异值为 $3,3$。普通特征多项式为 $\det(tI-A)=t^2-9$，其特征值为 $3,-3$；标准块 $H_3$ 的特征值反而是 $3i,-3i$。这验证了酉合同保留奇异值却不要求保留普通特征值。

</div>

<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

**88.2** 解。$u=e_1$，$Tu=(0,3,4)^\top$ 的范数为 $5$，令 $v=(0,3/5,4/5)^\top$，取 $w=(0,-4/5,3/5)^\top$。后二者长度均为一、内积 $(-12+12)/25=0$；它们的第一坐标皆为零，所以也与 $u$ 正交。直接作用矩阵得到
$$
Tu=5v,\qquad Tv=-5u,\qquad Tw=0.
$$
这里所有向量都是实的，所以共轭不改变向量。令 $U=(u,v,w)$，合并等式得 $A\bar U=U(H_5\oplus0)$，即 $A=U(H_5\oplus0)U^\top$。因此有唯一一个非零标准块，奇异值 $5,5,0$，秩二，零空间由 $w$ 生成。

</div>

<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

**88.3** 解。若阶数 $n$ 为奇数，由转置不改行列式，
$$
\det A=\det A^\top=\det(-A)=(-1)^n\det A=-\det A.
$$
因为系数域为复数，$2\det A=0$ 意味着 $\det A=0$，所以不可逆。这个论证本身并不足以判断某个偶数阶矩阵的秩。进一步使用酉合同标准形 $A=UBU^\top$，两侧矩阵可逆，故秩等于 $B$ 的秩。$B$ 的每个非零块 $H_\sigma$（$\sigma>0$）行列式为 $\sigma^2>0$、秩为二，余下零块秩为零。因此总秩是非零块个数的两倍，对任意阶数都是偶数。

</div>

<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

**88.4** 解。因为 $H_\sigma H_\sigma^\top=\sigma^2I_2$，而此矩阵各项均为实数，
$$
AA^*=\operatorname{diag}(4,4,1,1,0).
$$
故全部奇异值为 $2,2,1,1,0$，两个不同的正奇异值都出现两次。第一块和第二块各可逆，分别提供两个独立像方向；最后的零块提供零维的像。因此秩为 $4$，由秩-零度公式，核维数为 $5-4=1$。直接观察可知核由最后一个标准基向量生成。这与酉合同标准形中“非零块给偶数秩、零块给剩余维数”的结论一致。

</div>

<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

**88.5** 解。由 $A^\top=-A$，$T(x)=A\bar x$ 满足 $T^2=-AA^*$。给定 $u$ 属于 $\sigma^2$ 特征空间，所以
$$
Tv=\sigma^{-1}T^2u=-\sigma u,
\qquad \|v\|^2=\sigma^{-2}\|Tu\|^2=1.
$$
正交性可直接从 $\langle u,Tu\rangle=\bar u^\top A\bar u=0$ 得出，最后一步是因为任意复向量 $z$ 有 $z^\top A z=z^\top A^\top z=-z^\top A z$。因此 $u,v$ 正交且都是单位向量。如果一个非零 $u$ 满足 $Tu=\sigma u$，因为 $\sigma$ 为正实数，反线性给出 $T^2u=\sigma^2u$；然而 $T^2u=-\sigma^2u$，矛盾。所以不能像对称矩阵的 Takagi 分解那样选择逐列固定的单位方向，必须按上述正交对构造二维块。

</div>

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

**89.1** 解。矩阵束为 $\operatorname{diag}(1-\lambda,2)$，故 $d(\lambda)=2(1-\lambda)$ 是非零一次多项式，所以正则。有限根 $\lambda=1$ 的代数重数为一，此时核为 $\operatorname{span}(e_1)$，几何重数也为一。由命题 89.1，无穷远的代数重数为 $2-1=1$；齐次参数 $[1:0]$ 的特征空间为 $\ker B=\operatorname{span}(e_2)$，其维数也为一。因此两个射影特征值的代数重数总和恰是矩阵的阶数二；$B$ 不可逆只是导致出现无穷远特征值，并未破坏矩阵束正则性。

</div>

<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

**89.2** 解。有
$$
d(\lambda)=\det\begin{pmatrix}-\lambda&1\\0&-\lambda\end{pmatrix}
=\lambda^2.
$$
因此矩阵束正则，唯一有限特征值为零，其代数重数二。相应特征向量空间 $\ker A$ 为 $\operatorname{span}(e_1)$，几何重数一，小于代数重数。由于 $d$ 的次数已经等于阶数二，无穷远代数重数为零，且 $B=I_2$ 的核为零，也直接排除了无穷远特征值。此例说明即使广义问题退化为普通矩阵特征问题，也依然需要区分代数重数和特征空间维数。

</div>

<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

**89.3** 解。$A,B$ 分别有一个零对角元，两者都不可逆。但
$$
A-\lambda B=\operatorname{diag}(1,-\lambda),\qquad
d(\lambda)=-\lambda\not\equiv0.
$$
例如取移位 $c=1$，矩阵束值为 $\operatorname{diag}(1,-1)$，确可逆，所以正则。有限根零的代数重数一，特征空间是 $\operatorname{span}(e_2)$。多项式次数一而矩阵阶数二，故另有一个无穷远特征值，代数重数一；其特征空间为 $\ker B=\operatorname{span}(e_1)$，几何重数为一。这样有限与无穷远的代数重数各为一。

</div>

<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

**89.4** 解。对每个 $\lambda$，
$$
A-\lambda B=\operatorname{diag}(1-2\lambda,0),
$$
其行列式恒等于零。因此这是奇异矩阵束，没有任何参数 $c$ 能令 $A-cB$ 可逆。命题 89.1 明确要求 $d$ 为非零多项式，才能谈它的实际次数 $r$，以及由有限根和无穷远点的孤立零点重数获得代数重数。这里所有参数对应的行列式都为零，且每个参数都至少有公共核方向 $e_2$；零多项式不存在这样的有限根重数计数。因此不能把正则矩阵束的 $n-r$ 公式用到这个例子。

</div>

<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

**89.5** 解。$A$ 可逆，故选 $c=0$ 得 $T=A^{-1}B=\operatorname{diag}(1/2,0,-1/3)$。它的非零特征值分别为 $1/2,-1/3$，由倒数变换给有限值 $2,-3$，各重数一；零特征值出现一次，对应无穷远代数重数一。直接行列式为
$$
d(\lambda)=(2-\lambda)\cdot1\cdot(3+\lambda),
$$
两个有限根果然均为单根，次数二比矩阵阶数三少一，故无穷远重数也为一。相应特征空间依次是 $\operatorname{span}(e_1)$、$\operatorname{span}(e_3)$、$\operatorname{span}(e_2)$，与 $T$ 的相应特征空间一致。

</div>

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

**90.1** 解。选 $c=0$，得 $C=I_2$、$T=B=J_2(0)$。因为 $T\ne0,T^2=0$，秩序列为 $2,1,0,0,\ldots$，稳定指数二。故稳定核 $K=\mathbb C^2$、稳定像 $W=0$。矩阵束已经是纯无穷远块 $I_2-\lambda J_2(0)$，行列式恒为一，所以没有有限特征值。无穷远的代数重数为二，等于幂零块总维数；而对应的特征空间为 $\ker B=\operatorname{span}(e_1)$，几何重数为一。这也从幂零 Jordan 块只有一个独立核方向得到。

</div>

<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

**90.2** 解。$C=A$ 可逆，$T=C^{-1}B=\operatorname{diag}(1/2,0)$，稳定像与稳定核分别为 $\operatorname{span}(e_1),\operatorname{span}(e_2)$。所以在原来的标准基中，$T_f=(1/2),N=(0)$，于是 $F=(2),N_\infty=(0)$。目标形为
$$
\operatorname{diag}(2-\lambda,1-\lambda\cdot0).
$$
事实上原矩阵束本来就是该形，故可直接选左右常数矩阵 $P=Q=I_2$。若沿定理的步骤构造，第一次左乘 $C^{-1}=\operatorname{diag}(1/2,1)$，随后左乘 $\operatorname{diag}(2,1)$ 使有限块归一化，两者乘积正好为恒等。同样得到一个有限单根 $2$ 和一个无穷远单根。

</div>

<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

**90.3** 解。$c=0$ 可取，$T=B=(1/2)\oplus J_2(0)$。稳定指数二，稳定像为 $\operatorname{span}(e_1)$，稳定核为 $\operatorname{span}(e_2,e_3)$。所以 $F=(2)$、$N_\infty=J_2(0)$，原矩阵束左乘 $\operatorname{diag}(2,1,1)$ 后成为
$$
(2-\lambda)\oplus(I_2-\lambda J_2(0)).
$$
因此有限特征值唯一为 $2$，代数重数一。无穷远代数重数等于幂零块维数二；几何重数等于 $\dim\ker J_2(0)=1$，即 $B$ 的核维数。直接计算原行列式为 $1-\lambda/2$，次数一；也验证无穷远重数为 $3-1=2$。

</div>

<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

**90.4** 解。$c=0$ 时 $T_c=(1/2)\oplus J_2(0)$。取 $d=1$，矩阵 $A-B=(1/2)\oplus(I_2-J_2(0))$ 可逆，其逆为 $(2)\oplus(I_2+J_2(0))$。所以
$$
T_d=(1)\oplus (I_2+J_2(0))J_2(0)=(1)\oplus J_2(0).
$$
两者的非零一维块均可逆，而两维幂零块完全相同。两种秩序列均为 $3,2,1,1,\ldots$，稳定指数均二；稳定核均为 $\operatorname{span}(e_2,e_3)$，稳定像均为 $\operatorname{span}(e_1)$。这直接验证稳定子空间不受移位影响。有限特征值也一致：由 $c+1/\mu=0+2=2$ 和 $d+1/\mu'=1+1=2$ 得同一数值。

</div>

<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

**90.5** 解。两个矩阵束都为正则，因为
$$
\det(I_3-\lambda J_3(0))=1=\det(I_3-\lambda0_3)
$$
对任意有限 $\lambda$ 成立。因此都没有有限特征值，无穷远代数重数均为三。然而第一个的 $\ker J_3(0)$ 维数为一，所以无穷远几何重数为一；第二个的 $\ker 0_3$ 维数为三，所以几何重数为三。选择 $c=0$ 时，$T$ 分别为 $J_3(0)$ 和 $0_3$，稳定指数分别为三与一，因为三阶 Jordan 块第三次幂才为零，而零矩阵第一次幂即为零。严格等价必保持对应特征向量空间维数，但这里无穷远几何重数不同，所以不能严格等价。仅比较行列式多项式无法识别这一差异。

</div>

## 第九十一章

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

**91.1** 解。按首行展开有
$$
\det\begin{pmatrix}a&b&0\\0&c&d\\e&0&f\end{pmatrix}=acf+bde.
$$
主对角位置构成大小三的匹配，因此最大匹配三、结构秩三，行列式多项式也确实不恒为零。取 $a=b=c=d=f=1,e=-1$，则所有允许位置均非零，行列式却为 $1-1=0$。此时左上二阶子式为 $\det\begin{pmatrix}1&1\\0&1\end{pmatrix}=1$，所以秩至少二；由三阶行列式为零，秩至多二，恰为二。这个具体赋值说明结构秩是最大可能秩，并不意味着所有非零赋值必实现它。

</div>

<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

**91.2** 解。选第一行第一列、第三行第二列，可得大小二的匹配。但第一、第二行都只与第一列邻接，所以二者不可能同时被匹配。取左顶点集合 $S=\{r_1,r_2\}$，其邻居 $N(S)=\{c_1\}$，Hall 亏量 $2-1=1$，从而最大匹配至多二。结合构造，结构秩为二。令所有允许变量 $a,b,c,d$ 均取一，所得矩阵
$$
\begin{pmatrix}1&0&0\\1&0&0\\0&1&1\end{pmatrix}
$$
的第一、第三行线性无关，而第二行与第一行相同，所以秩正好二。该赋值不仅达到最大可能秩，而且所有允许位置都非零。

</div>

<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

**91.3** 解。选择 $(r_1,c_1),(r_2,c_2),(r_3,c_3)$，三个行端点及三个列端点互异，故构成覆盖所有行的匹配。对应前 3 列的子式为
$$
\det\begin{pmatrix}a&b&0\\0&c&d\\0&0&e\end{pmatrix}=ace,
$$
在独立变量意义下是非零多项式，所以结构秩等于三（不能超过行数）。对于任意行集合 $S$，刚才的匹配给其中每一行指定一个不同的邻居列，所有这些列都属于 $N(S)$，所以 $|N(S)|\ge|S|$。这直接核对 Hall 条件而不必列举各行集合。

</div>

<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

**91.4** 解。前三行只有公共邻居第一列，至多其中一行能被匹配；第四行虽然有三个邻居，也至多只能匹配一次。故最大匹配数至多二，选择 $(r_1,c_1),(r_4,c_2)$ 可达到二。取 $S=\{r_1,r_2,r_3\}$，其邻居数为一，故亏量为 $3-1=2$。又由于已有大小二的匹配，任一集合 $S'$ 的亏量至多未匹配行数 $4-2=2$，所以最大亏量恰为二。代入 (91.2) 得结构秩 $4-2=2$，与直接构造一致。即使第四行有更多允许位置，也不能缓解前三行集中于同一个列方向而造成的结构性亏损。

</div>

<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

**91.5** 解。若四个位置允许独立变量，符号行列式为 $ad-bc$，是非零多项式，且有大小二的主对角匹配。因此结构秩二；例如取 $a=d=2,b=c=1$ 得行列式三，秩二。若四项必须同为 $t$，则行列式变为 $t^2-t^2=0$，任意数值下矩阵不可逆。当 $t\ne0$ 时，两行相同且非零，所以秩恰为一；当 $t=0$ 时秩为零。故后者的最大可能秩一。独立变量论证依赖不同位置的单项式互异，这里不同排列项都变成同一个 $t^2$ 而抵消，所以不能用独立位置结构秩替代受约束参数族的真实最大秩。

</div>

## 第九十二章

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

**92.1** 解。按三条边 $1\to2,2\to3,3\to1$ 为列的次序，关联矩阵为
$$
A=\begin{pmatrix}-1&0&1\\1&-1&0\\0&1&-1\end{pmatrix}.
$$
三行之和为零向量，故整矩阵行列式为零。前两行前两列的子式是
$$
\det\begin{pmatrix}-1&0\\1&-1\end{pmatrix}=1,
$$
所以存在非零二阶子式。每列都恰有一个 $+1$ 和一个 $-1$，符合定理 92.1；因而所有方阵子式只能是 $0,1,-1$，矩阵全幺模。整矩阵行列式为零并不妨碍全幺模性，因为定义允许任何子式为零。

</div>

<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

**92.2** 解。任取 $[A\ I_m\ -I_m]$ 的方阵子矩阵。若没有从后两个单位矩阵块选列，子式就是 $A$ 的子式，已知符合要求。否则从其中取一列，它在选定行内至多有一个非零条目，且该条目为 $1$ 或 $-1$。如果该列为零，行列式为零；否则按该列展开，所得行列式是降一阶子矩阵的行列式乘一个 $\pm1$。注意即使同时选择了来自两个单位矩阵块的列，每次展开只去掉一列和对应的一行，剩余这些特殊列仍至多只有一个非零元素，故可反复使用同一规则。最终只剩 $A$ 的子矩阵或空子矩阵，所以结果始终是 $0,\pm1$，这证明增广矩阵全幺模。

</div>

<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

**92.3** 解。以 $1\to2$、$2\to3$ 为列，
$$
A=\begin{pmatrix}-1&0\\1&-1\\0&1\end{pmatrix}.
$$
等式三行分别是 $-x_1=-2$、$x_1-x_2=1$、$x_2=1$，故唯一解为 $(2,1)^\top$，满足非负性。它是整个可行集的唯一点，当然是顶点；也可按列独立判据核对：两个坐标都正，前两行对应子式行列式为一，故两列独立。关联矩阵全幺模，右端整数，因此定理 92.3 预言顶点是整数。具体的唯一解 $(2,1)$ 与预言相符。

</div>

<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

**92.4** 解。不等式系数矩阵为
$$
A=\begin{pmatrix}1&1\\1&0\end{pmatrix}.
$$
其一阶子式都是 $0$ 或 $1$，二阶行列式 $-1$，所以全幺模。可行集要求 $0\le x_1\le2$、$0\le x_2\le3-x_1$。四条边的有效端点为
$$
(0,0),\quad(2,0),\quad(2,1),\quad(0,3).
$$
这些点分别由两个独立的边界等式交出；其余边上的非端点可写成相邻端点的非平凡凸组合，内部点也可在保持可行的方向作双向小扰动，所以没有其他顶点。四个顶点均为整数坐标，符合增广松弛变量后的定理 92.3。其余可行点不一定是整数，例如 $(1/2,1/2)$ 也满足约束。

</div>

<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

**92.5** 解。等式为 $x_1+x_2=1$ 与 $x_1-x_2=0$，故唯一解
$$
x_1=x_2=1/2.
$$
它满足非负性，因可行集仅这一点，确为顶点，但具有分数坐标，不是整数点。矩阵的二阶行列式为
$$
\det A=-1-1=-2,
$$
所以它并非全幺模。Cramer 法则在此除以 $-2$，即使右端为整数也可能产生分数。这个反例说明只知道系数矩阵和右端为整数不足以保证所有顶点整性；定理 92.3 的全幺模性是一个可靠的充分条件，而本例的整数性失效与不满足该条件一致。

</div>

## 第九十三章

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

**93.1** 解。按边 $1\to2,2\to3,3\to1$ 为列，关联矩阵为
$$
A=\begin{pmatrix}-1&0&1\\1&-1&0\\0&1&-1\end{pmatrix}.
$$
图连通，有 $n=3,m=3,c=1$，故秩 $n-c=2$。由 $Az=0$，得到 $-z_1+z_3=0,z_1-z_2=0,z_2-z_3=0$，所以 $\ker A=\operatorname{span}((1,1,1)^\top)$。另一方面，$A^\top p=0$ 要求 $p_2=p_1,p_3=p_2,p_1=p_3$，也得到 $\ker A^\top=\operatorname{span}((1,1,1)^\top)$。两者虽然此例中恰同坐标表达式，却分别属于边空间与顶点空间，维数公式分别为 $3-3+1=1$ 和 $1$。

</div>

<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

**93.2** 解。顶点 $4$ 为孤立顶点，故分支数为二。关联矩阵是
$$
A=\begin{pmatrix}-1&0\\1&-1\\0&1\\0&0\end{pmatrix}.
$$
其像根据 (93.2) 恰是满足 $z_1+z_2+z_3=0$ 且 $z_4=0$ 的顶点向量空间。该空间维数二，因此秩为 $4-2=2$。边空间总维数仅为二，故核维数 $2-2=0$。直接检验 $Az=0$ 的第一行给 $z_1=0$，第三行给 $z_2=0$，也得边循环空间只有零向量。这与该图为森林、没有额外循环边相符。

</div>

<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

**93.3** 解。边 $e_4:4\to1$ 加入树后，沿 $1\to2\to3\to4$ 返回，得到 $u=(1,1,1,1,0)^\top$；边 $e_5:1\to3$ 加入树后，沿 $3\to2\to1$ 返回，得到 $v=(-1,-1,0,0,1)^\top$。关联矩阵为
$$
A=\begin{pmatrix}-1&0&0&1&-1\\1&-1&0&0&0\\0&1&-1&0&1\\0&0&1&-1&0\end{pmatrix}.
$$
将 $u,v$ 分别代入可得四行结果都为零，故均属于循环空间。在第 4、5 坐标，$u,v$ 分别为 $(1,0),(0,1)$；所以任意零线性组合的系数必须均为零，二者线性无关。图连通且 $m-n+c=2$，故恰构成基本循环基。

</div>

<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

**93.4** 解。按边方向计算顶点值之差：
$$
A^\top p=(1-0,2-1,4-2,0-4,2-0)^\top
=(1,1,2,-4,2)^\top.
$$
与 $u=(1,1,1,1,0)^\top$ 的内积为 $1+1+2-4=0$；与 $v=(-1,-1,0,0,1)^\top$ 的内积为 $-1-1+2=0$。因为 $u,v$ 是上一题构造的循环基，与二者都正交即与其每个线性组合正交，所以与全部循环空间正交。也可直接用 $\langle A^\top p,z\rangle=\langle p,Az\rangle=0$ 对任意 $z\in\ker A$ 给出同一证明。

</div>

<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

**93.5** 解。图有一个三角环分支、一个两顶点单边分支、一个孤立顶点，故 $c=3$；边数 $m=3+1=4$、顶点数 $n=6$。关联矩阵秩为 $n-c=3$，循环空间维数 $m-n+c=4-6+3=1$，割空间维数 $n-c=3$。将三角形三条边依照环方向定向，单边任意定向，并以三角形三边后接单边为列顺序，则
$$
z=(1,1,1,0)^\top
$$
是一个非零循环向量：三角形各顶点流入与流出均为一，单边对应系数为零，孤立点自动余额为零。因循环空间维数一，此向量即构成一组基。割空间则与该循环方向正交，维数三。

</div>

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

**94.1** 解。每个对角元为该顶点的入射边权之和，非对角元为对应边权的负值。因此
$$
L=\begin{pmatrix}2&-2&0\\-2&5&-3\\0&-3&3\end{pmatrix}.
$$
删第三行列得到 $\begin{pmatrix}2&-2\\-2&5\end{pmatrix}$，行列式 $2\cdot5-4=6$。这幅图本身是一棵生成树，必须保留两条边才能连通，故只有唯一生成树，权重乘积 $2\cdot3=6$。与删根行列式完全相等。图连通还可知 $L$ 的核仅由全一向量生成，秩为二；虽然原矩阵奇异，删根子矩阵却正定并有正行列式。

</div>

<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

**94.2** 解。由边权构造
$$
L=\begin{pmatrix}4&-1&-3\\-1&3&-2\\-3&-2&5\end{pmatrix}.
$$
删除第一行列的行列式为 $3\cdot5-(-2)^2=11$，删除第三行列的行列式为 $4\cdot3-(-1)^2=11$。三角形共有三个生成树，每棵树保留其中两条边，权重乘积分别为 $1\cdot2,1\cdot3,2\cdot3$，总和 $2+3+6=11$。因此两种不同根选择得到相同行列式，且与所有生成树权重和相等，直接验证了根选择不影响加权矩阵树公式。

</div>

<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

**94.3** 解。无权意味着边权均为一。删第四行列后得到
$$
L_4=\begin{pmatrix}2&-1&0\\-1&2&-1\\0&-1&2\end{pmatrix}.
$$
沿首行展开，行列式为 $2(4-1)+(-2)=4$，所以矩阵树定理给出生成树数量为四。另一方面，此环共有四条边，生成树必须恰含三个；删除任意一条边后得到连接四个顶点的路径，无环且连通，确为生成树。四种删边方式得到四棵不同的树，也没有其他三边选取方式，因此独立计数同样得到四。

</div>

<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

**94.4** 解。两个独立分支分别为 $\{1,2\}$ 与 $\{3,4\}$，故 $c=2$。由构造
$$
L=\begin{pmatrix}2&-2&0&0\\-2&2&0&0\\0&0&5&-5\\0&0&-5&5\end{pmatrix}.
$$
每个分支上的常数函数构成一个核方向，所以核维数二、秩 $4-2=2$。删第一行列后得到
$$
L_1=\begin{pmatrix}2&0&0\\0&5&-5\\0&-5&5\end{pmatrix},
$$
行列式为 $2(25-25)=0$。原图不连通，所以不存在覆盖全部四个顶点的生成树，权重求和为空集、值为零。此时删根矩阵仍保留另一分支的常数核方向，因而不可能正定，也正好对应行列式为零。

</div>

<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

**94.5** 解。对任意删根坐标向量 $x\in\mathbb R^{n-1}$，扩展为顶点向量 $p$，使根坐标取零、其余坐标就是 $x$。按主子矩阵定义，
$$
x^\top L_r x=p^\top Lp
=\sum_{e:u\to v}w_e(p_v-p_u)^2\ge0.
$$
若等号成立，由每条边权严格正，得到每条边两端取值相等。图连通，故所有顶点取相同值，而根处为零，迫使 $p=0,x=0$。所以任意非零 $x$ 都使平方值严格为正，$L_r$ 正定，其行列式为正特征值的乘积，故严格为正。矩阵树定理还给出另一解释：连通图至少有一棵生成树，各边权都正，所以生成树权重和严格为正。两种论证彼此一致。

</div>

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

**95.1** 解。内部只有顶点 $2$，其两条边权分别为 $2,3$。条件 $(Lp)_2=0$ 给
$$
2(p_2-0)+3(p_2-1)=0,\qquad p_2=3/5.
$$
它恰是相邻值按边权的加权平均 $(2\cdot0+3\cdot1)/(2+3)=3/5$。能量为
$$
E(p)=2(3/5)^2+3(1-3/5)^2
=18/25+12/25=6/5.
$$
给定边界覆盖连通分支，内部块 $(5)$ 正定，所以这是唯一解；由 (95.4)，也是全体满足边界的顶点向量中唯一的能量最小点。

</div>

<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

**95.2** 解。顶点 $3$ 是唯一内部顶点，连接到顶点 $2$ 的权重为 $2$、连接到 $1$ 的权重为 $3$。因此
$$
(2+3)p_3=3p_1+2p_2=2,\qquad p_3=2/5.
$$
三条边的能量逐项相加得
$$
E(p)=1(1-0)^2+2(2/5-1)^2+3(0-2/5)^2
=1+18/25+12/25=11/5.
$$
内部块为 $(5)$，右端等于 $2$，故上述方程就是 (95.2)。其正定性与边界命中所在连通分支相符；由命题 95.2，所得值 $2/5$ 位于两个边界值 $0,1$ 之间。

</div>

<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

**95.3** 解。图的分支是 $\{1,2\}$ 与 $\{3,4\}$，只有第一个分支含边界。内部条件对顶点 $2$ 给出 $p_2-p_1=0$，故 $p_2=5$。对顶点 $3,4$，两式分别为 $p_3-p_4=0,p_4-p_3=0$，只要求两值相同。因此全部解为
$$
p=(5,5,t,t)^\top,\qquad t\in\mathbb R.
$$
第二个分支内部块为 $\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$，它有非零常数核向量，故整个内部块不可逆。边界没有命中第二个分支，即定理 95.1 所需的唯一性假设失效，结果确实留下任意常数自由度。

</div>

<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

**95.4** 解。边端值为 $p_1=-1,p_3=2$，内部方程为
$$
(p_2+1)+(p_2-2)=0,\qquad p_2=1/2.
$$
显然 $-1<1/2<2$，核对了最大值原理；这也直接是相邻顶点值的算术平均。能量为
$$
E(p)=(1/2+1)^2+(2-1/2)^2=9/4+9/4=9/2.
$$
若另取内部值 $x$，由 (95.4) 或直接完成平方得 $E(x)=9/2+2(x-1/2)^2$，所以最小值为 $9/2$ 且仅在 $x=1/2$ 达到，与唯一 Dirichlet 解一致。

</div>

<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

**95.5** 解。任意边界值 $a,b$ 给内部方程 $5p_2=2a+3b$，故 $p_2=(2a+3b)/5$。按边界 $1,3$ 再内部 $2$ 的次序，边界块为 $\operatorname{diag}(2,3)$，边界至内部的列为 $(-2,-3)^\top$，内部块为 $(5)$。因此
$$
S=\begin{pmatrix}2&0\\0&3\end{pmatrix}
-\tfrac15\begin{pmatrix}4&6\\6&9\end{pmatrix}
=\tfrac65\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$
其二次型为 $(6/5)(b-a)^2$。直接代替内部值，原图能量为
$$
2\left(\tfrac35(b-a)\right)^2+3\left(\tfrac25(b-a)\right)^2
=\tfrac65(b-a)^2,
$$
确实吻合。$S$ 的核为常数向量的张成，正好对应边界同值时的零能量。

</div>

## 第九十六章

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

**96.1** 解。路径是一棵树，给定方向均从 $1$ 向 $3$ 前进，所以唯一单位流为 $(1,1)^\top$：出发点净余额 $-1$、中间净余额零、终点净余额 $1$。按树公式
$$
R(1,3)=1/2+1/3=5/6.
$$
由 $f_*=DA^\top p$，两条边分别满足 $2(p_2-p_1)=1$ 和 $3(p_3-p_2)=1$。固定 $p_1=0$，得 $p_2=1/2,p_3=5/6$。于是向量 $p=(0,1/2,5/6)^\top$ 的端点差为 $5/6$，且 $Lp=Af_*=e_3-e_1$，这与 (96.2) 完全一致。

</div>

<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

**96.2** 解。指定 $p_1=0,p_2=1$，内部顶点 $3$ 满足 $5p_3=2$，即 $p_3=2/5$。单位端点差下的最小能量为
$$
1(1-0)^2+2(2/5-1)^2+3(0-2/5)^2
=1+18/25+12/25=11/5.
$$
由于该向量满足内部 Dirichlet 方程且图连通，上一章保证它确为唯一满足指定边界的能量最小点。由定理 96.2，有效电阻是此最小能量的倒数，故
$$
R(1,2)=5/11.
$$
若直接求单位净余额电势，可将上述边值向量乘以 $5/11$，其端点差正是 $5/11$。

</div>

<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

**96.3** 解。按给定环方向，令边系数依次为 $f_1,f_2,f_3$。单位净余额 $b=e_2-e_1$ 的条件给 $f_2=f_3=t$、$f_1=1+t$。所有权重为一，所以边能量为
$$
(1+t)^2+2t^2=3(t+1/3)^2+2/3.
$$
唯一最小点为 $t=-1/3$，对应 $f=(2/3,-1/3,-1/3)^\top$，最小能量 $2/3$ 即有效电阻。若改求端点值 $p_1=0,p_2=1$ 的 Dirichlet 问题，内部值 $p_3=1/2$，其能量 $1+1/4+1/4=3/2$，倒数为 $2/3$，核对两个变分公式。负的边系数只表示沿所选边方向的反向流动。

</div>

<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

**96.4** 解。图的两个分支分别为 $C_1=\{1,2\}$ 和 $C_2=\{3,4\}$。向量 $b=e_4-e_1$ 在第一分支上的坐标和为 $-1$，第二分支上为 $+1$。根据关联矩阵像空间的分支和为零刻画，$b\notin\operatorname{im}A$，所以 $Af=b$ 无解。由于 $Lp=A(DA^\top p)\in\operatorname{im}A$ 对所有 $p$ 都成立，$Lp=b$ 也无解。虽然 $b$ 在整个图上的坐标和为零，但还需要在每个分支内分别平衡。本章的两个变分公式以不同端点在同一个连通图内为前提；跨分支时单位流可行集为空，也就不能按本章公式给出有限的能量最小值。

</div>

<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

**96.5** 解。变化前，树路径上的有效电阻由倒数权重相加，$R=1/2+1/3=5/6$。变化后成为
$$
R'=1/4+1/3=7/12.
$$
因 $7/12<5/6$，有效电阻严格下降，符合边权单调性。单位端点差下，最小能量分别为倒数 $6/5$ 与 $12/7$，因此该最小能量反而增加。可直接核对变化后给定 $p_1=0,p_3=1$ 的内部解为 $p_2=3/(4+3)=3/7$，能量
$$
4(3/7)^2+3(4/7)^2=36/49+48/49=12/7.
$$
与倒数变分公式一致。

</div>

## 第九十七章

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

**97.1** 解。完全图每顶点度数为三，邻接矩阵是 $\mathbf1\mathbf1^\top-I$，故
$$
L=4I-\mathbf1\mathbf1^\top.
$$
它在常数方向上为零，在常数正交补（三维）上为 $4I$，所以全部特征值按重数为 $0,4,4,4$，代数连通度为四。若 $S$ 的大小为 $a$、补集大小为 $b=4-a$，每个跨割顶点对恰有一条无权边，故割权等于 $ab$。上界 (97.3) 为 $4ab/(ab)=4$，恰等于实际值。于是任取非空真集合都能达到这一上界。

</div>

<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

**97.2** 解。由路径的度数 $1,2,1$ 和相邻边，
$$
L=\begin{pmatrix}1&-1&0\\-1&2&-1\\0&-1&1\end{pmatrix}.
$$
令 $v_1=(1,1,1)^\top,v_2=(1,0,-1)^\top,v_3=(1,-2,1)^\top$，三对内积都为零，均非零，因此它们张成三维空间。直接乘法得到
$$
Lv_1=0,\quad Lv_2=v_2,\quad Lv_3=3v_3.
$$
全部特征值即 $0,1,3$，代数连通度为 $\lambda_2=1$。也可直接用 $v_2$ 代入 (97.1)，其坐标和零且 Rayleigh 商为一，取得相应最小值。

</div>

<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

**97.3** 解。$S$ 与补集各有两个顶点，中心化指标向量为
$$
x=\mathbf1_S-\tfrac12\mathbf1=(1/2,1/2,-1/2,-1/2)^\top.
$$
四个平方和为 $4\cdot1/4=1$。路径中仅边 $2-3$ 跨越此割，两端差为一，其权重为一，其余两边两端差为零。故 $x^\top Lx=1$，Rayleigh 商为 $1/1=1$，所以 $\lambda_2\le1$。直接使用 (97.3)，得到 $n w(S,S^c)/(ab)=4\cdot1/(2\cdot2)=1$，与计算相同。这只是一个上界，不能仅凭试探向量断言实际的 $\lambda_2$ 就是一。

</div>

<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

**97.4** 解。增加 $1-3$ 后，图变成完全图 $K_3$。新 Laplacian 为 $L'=3I-\mathbf1\mathbf1^\top$，其特征值 $0,3,3$；旧路径由 97.2 知为 $0,1,3$。按非减次序比较，第一和第三特征值均不变，第二特征值从一增至三。由于
$$
L'-L=(e_3-e_1)(e_3-e_1)^\top\succeq0,
$$
所有特征值不下降，确实核对了谱单调性。但这不表示每个特征值都严格增加，例如旧最大特征向量 $(1,-2,1)^\top$ 在新边两个端点取值相同，所以新边没有改变这个方向的能量与特征值。

</div>

<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

**97.5** 解。令顶点 $1$ 为中心，其余为叶。则
$$
L=\begin{pmatrix}3&-1&-1&-1\\-1&1&0&0\\-1&0&1&0\\-1&0&0&1\end{pmatrix}.
$$
常数向量特征值零；中心坐标零且三个叶坐标和为零的二维空间上，$Lx=x$，故特征值一重数二。向量 $(3,-1,-1,-1)^\top$ 作用后等于自身的四倍，该方向与前述三个方向正交，所以全部特征值为 $0,1,1,4$。最大度数三，(97.5) 给出 $\lambda_4\le6$，实际为四。取一个叶顶点为 $S$，割权一、$a=1,b=3$，给出 $\lambda_2\le4/3$，而实际代数连通度为一。两个上界都成立但不锐。

</div>

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

**98.1** 解。路径度数依次为 $1,2,1$，故 $D_v=\operatorname{diag}(1,2,1)$，归一化矩阵为
$$
\mathcal L=\begin{pmatrix}
1&-1/\sqrt2&0\\-1/\sqrt2&1&-1/\sqrt2\\0&-1/\sqrt2&1
\end{pmatrix}.
$$
向量 $u_0=(1,\sqrt2,1)^\top,u_1=(1,0,-1)^\top,u_2=(1,-\sqrt2,1)^\top$ 彼此正交，直接计算分别满足 $\mathcal L u_j=j u_j$（$j=0,1,2$），所以三个特征值为 $0,1,2$。原图的二分划分为 $\{1,3\}$ 和 $\{2\}$；尤其 $u_2$ 在乘以 $D_v^{-1/2}$ 后变成 $(1,-1,1)$，每条边两端值相反，正符合命题 98.1。

</div>

<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

**98.2** 解。三角形每顶点度数二，$D_v=2I$；普通 Laplacian 是 $L=3I-\mathbf1\mathbf1^\top$，故
$$
\mathcal L=\tfrac12L=\tfrac32I-\tfrac12\mathbf1\mathbf1^\top.
$$
常数方向特征值零，常数正交补中的两个独立方向特征值均为 $3/2$，所以谱为 $0,3/2,3/2$，不含 $2$。图含三边奇环，无法将每条边的端点划到两个不同顶点集（沿环交替划分会在第三条边产生冲突），因此不是二分图，与判据一致。普通 Laplacian 的 $\lambda_2=3$，归一化谱隙 $\theta_2=3/2$，二者在此处相差常数因子二，原因是度数矩阵恰为 $2I$。

</div>

<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

**98.3** 解。将每行邻接权重除以该顶点度数，得
$$
P=\begin{pmatrix}0&1&0\\1/2&0&1/2\\0&1&0\end{pmatrix},
\qquad
\pi=(1/4,1/2,1/4)^\top.
$$
对相邻顶点 $1,2$，有 $\pi_1P_{12}=1/4$、$\pi_2P_{21}=1/4$；对 $2,3$，有 $\pi_2P_{23}=1/4$、$\pi_3P_{32}=1/4$。不相邻点的两个方向概率均为零，自身也自动满足详细平衡。直接乘积给
$$
\pi^\top P=(1/4,1/2,1/4)=\pi^\top,
$$
验证了平稳性。π 的每个分量都正且和为一，这与度数归一化定义一致。

</div>

<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

**98.4** 解。由 98.1 的归一化谱 $0,1,2$，普通转移矩阵 $P$ 的特征值为 $1,0,-1$，所以 $\widetilde P=(I+P)/2$ 的特征值为 $1,1/2,0$。对 $f=(1,0,-1)^\top$，由 98.3 中的 $P$，直接算得 $Pf=0$，故
$$
\widetilde P^t f=(1/2)^t f.
$$
又 $\bar f_\pi=(1/4)\cdot1+(1/2)\cdot0+(1/4)\cdot(-1)=0$，$\|f\|_\pi^2=1/2$。因此左侧范数为 $(1/2)^t/\sqrt2$，右侧为 $(1-\theta_2/2)^t/\sqrt2=(1/2)^t/\sqrt2$。这确实是一条达到收敛上界的特征方向。

</div>

<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

**98.5** 解。设唯一边权为 $w>0$，每个顶点度数均为 $w$，归一化后的概率必为 $1$ 地走向另一个顶点。所以
$$
P=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\qquad
\widetilde P=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$
普通矩阵每次交换两个坐标，$P^2=I$，对初始函数 $(1,-1)^\top$ 会反复取正负而不收敛。平稳权重为 $(1/2,1/2)$；对于任意实函数 $(a,b)^\top$，懒惰转移后为 $((a+b)/2,(a+b)/2)^\top$，恰为平衡常数，之后不再变化。其原因是非常数方向的普通特征值为 $-1$，而懒惰转移把它映成零。

</div>

## 第九十九章

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

**99.1** 解。三角形每个顶点度数二。对 $0<t<1$，集合为值取 $1,3$ 的两个顶点，体积四、割权二；对 $1<t<3$，仅保留值取三的顶点，体积二、割权二；其余正阈值下为空。因此
$$
\int_0^\infty w(S_t,S_t^c)\,dt=2(1)+2(2)=6,
$$
而三条边的绝对差分别为 $1,2,3$，其和也是六。体积积分 $4(1)+2(2)=8$，与 $\sum_v d_v x_v=2(0+1+3)=8$ 一致。端点阈值处是有限个点，不改变积分结果，故两条恒等式均得到验证。

</div>

<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

**99.2** 解。度数为 $(2,5,3)$。对 $0<t<1$，$S_t=\{2,3\}$，割权为边 $1-2$ 的权重二，体积为 $5+3=8$。对 $1<t<2$，$S_t=\{3\}$，割权为边 $2-3$ 的权重三，体积三。对 $t>2$，集合为空。所以
$$
\int w(S_t,S_t^c)\,dt=2+3=5,\qquad
\int\operatorname{vol}(S_t)\,dt=8+3=11.
$$
两条边绝对差均为一，权重相加为 $2+3=5$。加权顶点值的和为 $2\cdot0+5\cdot1+3\cdot2=11$。这准确核对了余面积与体积恒等式；此处不是所有水平集合都属于小侧，但两条积分恒等式本来不要求小侧条件。

</div>

<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

**99.3** 解。四环每点度数二，总体积八，正支撑 $\{1,2\}$ 体积四，满足小侧条件。平方函数为 $(1,4,0,0)$：当 $0<t<1$ 时水平集 $\{1,2\}$ 的割权为二、体积四，导通比 $1/2$；当 $1<t<4$ 时水平集 $\{2\}$ 的割权为二、体积二，导通比一。原函数边能量为
$$
(1-2)^2+(2-0)^2+(0-0)^2+(0-1)^2=6,
$$
加权平方和为 $2(1^2+2^2)=10$。因而 (99.4) 的右端为 $\sqrt{12/10}=\sqrt{6/5}$，所选集合 $\{1,2\}$ 的导通比 $1/2$ 确不超过该上界。该例上界并不锐，但仍给出正确保证。

</div>

<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

**99.4** 解。平方函数 $x=(1,4,0,0)$ 沿四条边的绝对差分别是 $3,4,0,1$，其和为八；度数加权和为 $2(1+4)=10$，所以 (99.3) 右端是 $8/10=4/5$。在长度一的阈值区间 $(0,1)$ 中，导通比 $1/2$、体积四；在长度三的 $(1,4)$ 中，导通比一、体积二。因此以“体积乘区间长度”为权重的平均确为
$$
\frac{(1/2)\cdot4\cdot1+1\cdot2\cdot3}
{4\cdot1+2\cdot3}=\frac8{10}=\frac45.
$$
第一个水平集合导通比 $1/2\le4/5$，与扫割平均原理的结论一致。

</div>

<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

**99.5** 解。由于 $x_1=x_2=1$，对于任何同一个实阈值 $t$，$x_1>t$ 与 $x_2>t$ 同真或同假，所以用严格阈值不能分开顶点 $1,2$。当 $0<t<1$ 时，水平集是 $\{1,2\}$，边 $2-3$ 是唯一跨割边，割权一；当 $t>1$ 时为空。故余面积积分为 $1$，而普通边差和 $|1-1|+|1-0|=1$。若在 $t=1$ 时改用大于等于，集合该点处不同；在 $t=0$ 处也可能不同。但只改变有限个积分点处的阶梯函数值，所以积分不变。这说明扫割必须按真正不同的坐标值分区，而不是任意拆分相同值的顶点。

</div>

## 第一百章

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

**100.1** 解。三顶点路径的度数为 $(1,2,1)$，总体积四，故允许体积最多二。非空小侧集合有两个单独叶顶点、单独中心顶点、以及两叶组成的集合。它们的导通比分别为 $1/1,1/1,2/2,2/2$，都等于一，所以 $h=1$。由 98.1 的归一化谱 $0,1,2$，第二特征值为 $\theta_2=1$。因此
$$
h^2/2=1/2\le\theta_2=1\le2h=2.
$$
两个不等式均成立；这个小图尽管容易直接枚举有效集合，仍可用于检验体积归一化的常数约定。

</div>

<div data-mb-solution="ch100-ex02-answer" data-mb-for="ch100-ex02">

**100.2** 解。无权三角形每点度数二、总体积六，体积至多三的非空集合只能是一顶点集合。单个顶点割权二，体积二，故 $h=1$。归一化 Laplacian 为 $\frac32I-\frac12\mathbf1\mathbf1^\top$，在常数正交补上乘以 $3/2$，所以 $\theta_2=3/2$。于是
$$
1/2\le3/2\le2.
$$
上下界均成立，上界严格大于实际第二特征值，并没有达到等号。即使所有非空小侧集合具有相同导通比，中心化的指标向量给出的估计仍可能不达到 $2h$；该上界还用了小侧体积至多另一侧体积的比较。

</div>

<div data-mb-solution="ch100-ex03-answer" data-mb-for="ch100-ex03">

**100.3** 解。四环度数均为二，总体积八，允许集合至多含两个顶点。一顶点集合的导通比一；两个相邻顶点的割权二、体积四，导通比 $1/2$；两个相对顶点割权四、体积四，导通比一。因此 $h=1/2$。加权邻接矩阵为向右和向左循环移位之和，按 Fourier 对角化，其谱为 $2,0,-2,0$。于是 $\mathcal L=I-W/2$ 的谱按非减顺序为 $0,1,1,2$，$\theta_2=1$。代入得到
$$
1/8=h^2/2\le1=\theta_2=2h.
$$
上界达到等号，而下界较松，验证了一幅具体图上的 Cheeger 比较。

</div>

<div data-mb-solution="ch100-ex04-answer" data-mb-for="ch100-ex04">

**100.4** 解。路径度数为 $(1,2,2,1)$，总体积六，小侧体积至多三。单顶点的导通比均为一；两端相邻的集合 $\{1,2\},\{3,4\}$ 各体积三、割权一，导通比 $1/3$；两端点集合体积二、割权二，导通比一；非相邻的其他允许二顶点集合体积三、割权三，导通比一。三顶点集合体积至少四，均不允许。因此 $h=1/3$。

对 $f=(2,1,-1,-2)^\top$，直接算 $Lf=(1,1,-1,-1)^\top=(1/2)D_vf$，且加权和 $2+2-2-2=0$。同样检查四个线性无关函数
$$
(1,1,1,1),\quad(2,1,-1,-2),\quad(2,-1,-1,2),\quad(1,-1,1,-1)
$$
满足 $Lf=\theta D_vf$ 的 $\theta$ 依次为 $0,1/2,3/2,2$；由于乘以可逆的 $D_v^{1/2}$ 对应归一化特征向量，这些就是全部谱。所以 $\theta_2=1/2$，而
$$
1/18=h^2/2\le1/2\le2/3=2h.
$$
两边均成立。

</div>

<div data-mb-solution="ch100-ex05-answer" data-mb-for="ch100-ex05">

**100.5** 解。度数为 $(1,2,2,1)$，正部 $g=(2,1,0,0)$ 的支撑为 $\{1,2\}$，体积为 $1+2=3$，恰是总体积的一半。边能量为 $(2-1)^2+(1-0)^2+0^2=2$，加权平方和为 $1\cdot4+2\cdot1=6$，故 Rayleigh 商 $2/6=1/3$，小于 $\theta_2=1/2$，核对 (100.5)。

平方值为 $(4,1,0,0)$。阈值 $0<t<1$ 时，$S_t=\{1,2\}$，割权一、体积三，导通比 $1/3$；$1<t<4$ 时，$S_t=\{1\}$，割权与体积均为一，导通比一。因此可选择前一个水平集合，得到
$$
\phi(S_t)=1/3\le\sqrt{2/3}\le\sqrt{2\theta_2}=1.
$$
这里第一项是实际扫割，后两项分别是用 $g$ 的 Rayleigh 商和第二特征值得到的保证。这展示了取符号正部与阈值扫割确实能够找出满足证明中界的具体集合。

</div>

## 第一百零一章

<div data-mb-solution="ch101-ex01-answer" data-mb-for="ch101-ex01">

**101.1** 解。$A$ 的特征值为 $2+1=3$ 与 $2-1=1$，所以秩二且正定；$B$ 的特征值为 $1+1=2$ 与 $1-1=0$，秩一且半正定。逐项积为
$$
A\odot B=\begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
$$
它的特征值为 $2\pm1$，即 $1,3$，秩二且正定。由于 $B$ 的两个对角元均为一，命题 101.2 预言逐项积严格正定，与计算一致。这显示出两个因子不必都正定；即使其中一个秩为一，只要另一个正定并且半正定因子对角严格正，逐项积仍可满秩。

</div>

<div data-mb-solution="ch101-ex02-answer" data-mb-for="ch101-ex02">

**101.2** 解。给定向量组的 Gram 矩阵为
$$
B=\begin{pmatrix}1&0&1\\0&1&1\\1&1&2\end{pmatrix},
\qquad A=uu^\top=\begin{pmatrix}1&2&3\\2&4&6\\3&6&9\end{pmatrix}.
$$
故
$$
A\odot B=\begin{pmatrix}1&0&3\\0&4&6\\3&6&18\end{pmatrix}
=\operatorname{diag}(1,2,3)B\operatorname{diag}(1,2,3).
$$
两侧的对角矩阵均可逆，故秩等于 $B$ 的秩。其 Gram 向量生成整个 $\mathbb R^2$，秩为二，所以逐项积的秩也为二。因为 $A$ 秩一、$B$ 秩二，这个值达到 $\operatorname{rank}A\operatorname{rank}B=2$ 的上界。

</div>

<div data-mb-solution="ch101-ex03-answer" data-mb-for="ch101-ex03">

**101.3** 解。两组向量分别在各自的二维空间中张成全空间，所以两个 Gram 矩阵秩均为二，显式地
$$
A=\begin{pmatrix}1&1&0&0\\1&1&0&0\\0&0&1&1\\0&0&1&1\end{pmatrix},\qquad
B=\begin{pmatrix}1&0&1&0\\0&1&0&1\\1&0&1&0\\0&1&0&1\end{pmatrix}.
$$
两者逐项相乘得到 $I_4$，所以秩四，正是两个秩的乘积。也可从结构解释：对应四个张量向量分别为 $e_1\otimes e_1,e_1\otimes e_2,e_2\otimes e_1,e_2\otimes e_2$，形成四维张量积的正交归一基，所以逐项积的 Gram 矩阵就是单位矩阵。

</div>

<div data-mb-solution="ch101-ex04-answer" data-mb-for="ch101-ex04">

**101.4** 解。假设 $B_{ii}=0$，则 $(A\odot B)_{ii}=A_{ii}B_{ii}=0$。因此对非零标准基向量 $e_i$，
$$
e_i^*(A\odot B)e_i=0,
$$
违背严格正定性。由 Schur 乘积定理它仍正半定，只是不能严格正定。例如取
$$
A=\begin{pmatrix}2&1\\1&2\end{pmatrix},\quad
B=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$
则 $A$ 正定，$B$ 半正定，逐项积为 $\operatorname{diag}(2,0)$，恰有零特征值。严格正定判据中的“每个对角元严格正”确实是必要条件，不能仅替换成半正定性。

</div>

<div data-mb-solution="ch101-ex05-answer" data-mb-for="ch101-ex05">

**101.5** 解。$C$ 的特征值为 $3/2,1/2$，且对角元均为一，所以是相关矩阵。得到
$$
Y=\Phi_C(X)=\begin{pmatrix}2&3/2\\3/2&-1\end{pmatrix}.
$$
两矩阵的迹均为一。原 $X$ 的特征值为 $(1\pm\sqrt{45})/2$，而 $Y$ 的特征值为 $(1\pm\sqrt{18})/2$，由二次特征多项式公式得到。由于它们均为 Hermitian，诱导算子范数是特征值的最大绝对值，所以
$$
\|Y\|_2=(1+\sqrt{18})/2<(1+\sqrt{45})/2=\|X\|_2.
$$
这验证映射既保持迹又收缩 Hermitian 算子范数；本例中收缩为严格不等式。

</div>

## 第一百零二章

<div data-mb-solution="ch102-ex01-answer" data-mb-for="ch102-ex01">

**102.1** 解。逐项三次幂为
$$
A^{\odot3}=\begin{pmatrix}1&1/8\\1/8&1\end{pmatrix},
$$
其特征值 $1\pm1/8$ 即 $9/8,7/8$，两者正，符合逐项积正性。普通矩阵幂则可直接相乘得到
$$
A^2=\begin{pmatrix}5/4&1\\1&5/4\end{pmatrix},
\qquad
A^3=\begin{pmatrix}7/4&13/8\\13/8&7/4\end{pmatrix}.
$$
普通三次幂的非对角元为 $13/8$，明显不同于逐项三次幂的 $1/8$。差异来自普通乘法中还包含不同矩阵元素的交叉乘积和求和，而逐项幂只对原位置的单个數值作用。

</div>

<div data-mb-solution="ch102-ex02-answer" data-mb-for="ch102-ex02">

**102.2** 解。逐项作用时，每个原矩阵零元素都是标量零，指数值为一，所以
$$
\exp[A]=\begin{pmatrix}1&1\\1&e\end{pmatrix}.
$$
其第一主子式为一、行列式为 $e-1>0$，所以正定。原 $A$ 本身半正定，逐项指数正性也直接符合定理 102.2。普通矩阵指数对于已对角的矩阵只需要把对角特征值分别取指数，故
$$
\exp(A)=\begin{pmatrix}1&0\\0&e\end{pmatrix}.
$$
它保留了原来的特征空间分解，而逐项指数连非对角零元素都替换为一，因此两种结果不同。两者虽然在本例均正定，但来源和矩阵条目不相同。

</div>

<div data-mb-solution="ch102-ex03-answer" data-mb-for="ch102-ex03">

**102.3** 解。对任意实向量 $z$，
$$
z^\top Az=(\mathbf1^\top z)^2+(v^\top z)^2\ge0,
$$
所以 $A$ 正半定，且元素 $A_{ij}=1+v_iv_j>0$。逐项平方根为
$$
B=\begin{pmatrix}1&1&1\\1&5/4&\sqrt2\\1&\sqrt2&5/3\end{pmatrix}.
$$
将第二、第三行各减去第一行后，按第一列展开得
$$
\det B=(1/4)(2/3)-(\sqrt2-1)^2
=2\sqrt2-\frac{17}{6}.
$$
因为 $(17/12)^2=289/144>2$，故 $2\sqrt2<17/6$，行列式严格为负。因此 $B$ 不可能正半定。这是逐项平方根不总保持正半定性的明确反例，而不是普通矩阵谱平方根的反例。

</div>

<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

**102.4** 解。两点的距离平方为一，各自与自身的距离平方为零。因此
$$
G=\begin{pmatrix}1&e^{-1}\\e^{-1}&1\end{pmatrix}.
$$
其特征值为 $1+e^{-1}$ 和 $1-e^{-1}$，两者均严格正，所以秩为二且正定。在点完全相同的情形，所有距离平方为零，矩阵改成全一矩阵，秩一；令 $\gamma=0$ 也会使所有核值为一，同样秩一。严格正定条件中的点互异和 $\gamma>0$ 在此都有具体作用，虽然这两个边界情况下仍保持半正定性。

</div>

<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

**102.5** 解。取 $a=(1,2)^\top$，三个投影值为 $t_1=0,t_2=1,t_3=2$，两两不同。因 $\gamma>0$，Gaussian 矩阵通过可逆正对角合同化为 (102.2) 的逐项指数矩阵 $M$。若 $c^\top Mc=0$，则每个张量级数项均为零。取阶数 $0,1,2$，再分别与 $a^{\otimes k}$ 配对，得到
$$
c_1+c_2+c_3=0,\qquad c_2+2c_3=0,\qquad c_2+4c_3=0.
$$
后两式相减得 $2c_3=0$，继而 $c_2=0$，代第一式得 $c_1=0$。因此仅零向量能使 $M$ 的二次型为零，$M$ 正定，和它正对角合同的 Gaussian 矩阵也正定。这里使用了具体互异投影所产生的三阶 Vandermonde 方程。

</div>

## 第一百零三章

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

**103.1** 解。两两距离平方分别为 $1,9,4$，故
$$
D=\begin{pmatrix}0&1&9\\1&0&4\\9&4&0\end{pmatrix}.
$$
三个点的质心为 $(0+1+3)/3=4/3$，中心化后为 $-4/3,-1/3,5/3$，故其 Gram 矩阵
$$
B=\tfrac19\begin{pmatrix}16&4&-20\\4&1&-5\\-20&-5&25\end{pmatrix}.
$$
令 $H=I-\mathbf1\mathbf1^\top/3$，代入乘法可得 $HDH=-2B$，同样也由距离恒等式及 $H\mathbf1=0$ 直接推出。$B$ 是非零向量 $(-4,-1,5)^\top/3$ 的自外积，秩为一，所以资料的最小欧氏实现维数恰为一。

</div>

<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

**103.2** 解。两条直角边长度一，斜边平方长度二，所以
$$
D=\begin{pmatrix}0&1&1\\1&0&2\\1&2&0\end{pmatrix}.
$$
质心为 $(1/3,1/3)$，中心化点分别是 $(-1,-1)/3,(2,-1)/3,(-1,2)/3$，故 Gram 矩阵为
$$
B=\tfrac19\begin{pmatrix}2&-1&-1\\-1&5&-4\\-1&-4&5\end{pmatrix}.
$$
中心化点都在二维空间中，且第一、第二个向量组成的二维矩阵行列式为 $1/3\ne0$，所以张成整个平面；因此 $B$ 的秩为二。根据命题 103.2，最小欧氏实现维数为二，不能把这组距离精确实现为同一直线上的三个点。

</div>

<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

**103.3** 解。题设矩阵的对角元为零，其余元素为一，因此 $D=\mathbf1\mathbf1^\top-I_4$。取 $H=I_4-\mathbf1\mathbf1^\top/4$，由 $H\mathbf1=0,H^2=H$ 得
$$
B=-\tfrac12 HDH=\tfrac12H.
$$
$H$ 是向常数向量正交补的正交投影，所以正半定，秩为 $4-1=3$。因此 $B$ 正半定且秩三，距离数据可以欧氏实现，最小实现维数恰为三。也可显式取 $\mathbb R^4$ 内的点 $v_i=(e_i-\mathbf1/4)/\sqrt2$；它们位于三维超平面 $\mathbf1^\perp$，任意不同两点之差的平方长度为 $(1+1)/2=1$，故实现了给定资料。

</div>

<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

**103.4** 解。指定向量 $z=(1,-2,1)^\top$ 满足 $\mathbf1^\top z=0$，所以 $Hz=z$。直接计算
$$
Dz=(7,2,7)^\top,\qquad z^\top Dz=7-4+7=10.
$$
因此对 $B=-HDH/2$ 有 $z^\top Bz=-10/2=-5<0$，说明 $B$ 不正半定。由定理 103.1，不存在任何实欧氏空间能够实现这三个距离平方。也可从距离的基本三角不等式直接发现矛盾：对应距离为 $1,1,3$，其中 $3>1+1$。但矩阵判据给出了一个具体负二次型方向，且可推广检验更多点的整体几何相容性。

</div>

<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

**103.5** 解。两组点中第一点到其余两点距离均为一，后二点距离平方均为二，所以平方距离矩阵都等于
$$
\begin{pmatrix}0&1&1\\1&0&2\\1&2&0\end{pmatrix}.
$$
先将第一组点平移 $(-2,-1)$，得到 $(0,0),(1,0),(0,1)$。再用正交旋转矩阵
$$
Q=\begin{pmatrix}0&-1\\1&0\end{pmatrix}
$$
作用，三点依次变为 $(0,0),(0,1),(-1,0)$。所以整个变换写作 $u\mapsto Q(u-(2,1)^\top)$。平移保持点间差，矩阵 $Q$ 正交又保持差向量长度，因此这是所需的仿射等距变换，也具体核对了距离只决定点集到整体等距的结论。

</div>

## 第一百零四章

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

**104.1** 解。任意零和二维向量均可写为 $z=(a,-a)^\top$。此时
$$
z^\top Dz=-2ca^2.
$$
因此当且仅当 $c\ge0$ 时，所有这样的二次型非正，即 $D$ 具有负型。指数矩阵为
$$
K_\gamma=\begin{pmatrix}1&e^{-\gamma c}\\e^{-\gamma c}&1\end{pmatrix},
$$
特征值分别为 $1+e^{-\gamma c}$、$1-e^{-\gamma c}$。若 $c\ge0$，对每个 $\gamma\ge0$ 都有 $e^{-\gamma c}\le1$，所以两特征值非负。若 $c<0$，对任意 $\gamma>0$ 有 $e^{-\gamma c}>1$，第二特征值严格负。故全参数正半定条件也恰等价于 $c\ge0$，与定理 104.2 一致。

</div>

<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

**104.2** 解。三点坐标记为 $u_1=0,u_2=1,u_3=2$，平方距离矩阵为
$$
D=\begin{pmatrix}0&1&4\\1&0&1\\4&1&0\end{pmatrix}.
$$
因为 $D_{ij}=u_i^2+u_j^2-2u_i u_j$，对任意 $\sum_i z_i=0$ 的实向量，
$$
z^\top Dz
=\left(\sum_i z_i u_i^2\right)\left(\sum_j z_j\right)
+\left(\sum_i z_i\right)\left(\sum_j z_j u_j^2\right)
-2\left(\sum_i z_i u_i\right)^2
=-2(z_2+2z_3)^2\le0.
$$
所以该矩阵条件负半定。这一直接展开也揭示了“零和”约束如何准确消去距离表达式中的两个平方范数项。

</div>

<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

**104.3** 解。该矩阵第一行为 $(0,1,4,1)$，其余行按四环循环排列。取 $z=(1,-1,1,-1)^\top$，有 $Dz=(2,-2,2,-2)^\top=2z$，且 $\mathbf1^\top z=0$，故 $z^\top Dz=2\cdot4=8>0$，不具有负型。令 $\gamma=\log(4/3)$，有 $e^{-\gamma}=3/4$、$e^{-4\gamma}=81/256$，对应指数矩阵第一行为 $(1,3/4,81/256,3/4)$。同一个 $z$ 是其特征向量，特征值为
$$
1-2\cdot3/4+81/256=-47/256<0.
$$
因此指数矩阵在该参数下也确实非正半定，这是定理 104.2 不满足左端条件的一次具体见证。

</div>

<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

**104.4** 解。此时 $e^{-\gamma}=1/2$、$e^{-4\gamma}=1/16$，所以循环矩阵的系数列为 $(1,1/2,1/16,1/2)^\top$。按模四 Fourier 评价得到四个特征值
$$
2+\tfrac1{16},\quad1-\tfrac1{16},\quad
\tfrac1{16},\quad1-\tfrac1{16}.
$$
每个均严格正，因此这一个参数下的指数矩阵正定。但是定理 104.2 要求所有 $\gamma\ge0$ 时均正半定；上一题已给参数 $\log(4/3)$ 时的负特征值，故全参数条件不成立。原距离矩阵仍然不具有负型，此次计算只是进一步展示单参数正性无法代替定理所需的全称量词。

</div>

<div data-mb-solution="ch104-ex05-answer" data-mb-for="ch104-ex05">

**104.5** 解。令 $D=2D^{(1)}+3D^{(2)}$，对所有零和向量 $z$，
$$
z^\top Dz=2z^\top D^{(1)}z+3z^\top D^{(2)}z\le0.
$$
所以 $D$ 具有负型。由有限欧氏距离判据，存在欧氏向量组 $u_i,v_i$，分别实现两个原因。取拼接向量 $w_i=(\sqrt2u_i,\sqrt3v_i)$，有
$$
\|w_i-w_j\|^2=2\|u_i-u_j\|^2+3\|v_i-v_j\|^2=D_{ij},
$$
故得到明确欧氏实现。逐项指数因 $\exp(s+t)=\exp(s)\exp(t)$ 而满足
$$
K_\gamma(D)=K_{2\gamma}(D^{(1)})\odot K_{3\gamma}(D^{(2)}).
$$
两个矩阵对任意 $\gamma\ge0$ 都正半定，所以依据 Schur 积定理，其逐项积也正半定，与负型刻画一致。

</div>

## 第一百零五章

<div data-mb-solution="ch105-ex01-answer" data-mb-for="ch105-ex01">

**105.1** 解。四点成对互相抵消，质心为 $(0,0)$。协方差矩阵
$$
C=\tfrac14\begin{pmatrix}8&0\\0&2\end{pmatrix}
=\operatorname{diag}(2,1/2).
$$
最大特征值为二，对应水平向量 $e_1$；因 $2>1/2$，最佳一维主成分子空间唯一，是水平轴。由 (105.2)，最小总平方误差为 $4\cdot(1/2)=2$。也可直接在该轴上投影，前两个点不改变，后两个点均投影到原点，每个残差平方为一，总误差为二。保留的平方能量为八，总能量为十，与 (105.1) 一致。

</div>

<div data-mb-solution="ch105-ex02-answer" data-mb-for="ch105-ex02">

**105.2** 解。质心为 $(1,1)$，中心化点为 $(-1,-1),(1,-1),(-1,1),(1,1)$。这些点的平方坐标各自求和为四，交叉项和为零，故 $C=I_2$。对任意一维正交投影 $P$，
$$
\operatorname{tr}(PC)=\operatorname{tr}P=1,\qquad
\mathcal E=4(2-1)=4.
$$
由于最多只能保留一个协方差特征方向，而两个特征值都是一，这个误差正是最小可能值。每一条经过质心的直线都达到它，故最佳方向不唯一。定理 105.1 只要求用最高特征值方向，而命题 105.2 所需的分界谱隙在这里恰为零。

</div>

<div data-mb-solution="ch105-ex03-answer" data-mb-for="ch105-ex03">

**105.3** 解。行坐标的和均为零，确实已中心化。计算
$$
C=\tfrac13YY^\top=\tfrac13\begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
$$
向量 $(1,-1)^\top/\sqrt2$ 的特征值为一，向量 $(1,1)^\top/\sqrt2$ 的特征值为 $1/3$。前者是唯一的最佳一维方向空间，因分界特征值严格不同。三个数据列在该方向正交补上的得分分别为 $1/\sqrt2,0,-1/\sqrt2$，所以残差平方和为 $1/2+0+1/2=1$；同样由 (105.2) 得 $3\cdot(1/3)=1$。两个计算一致。

</div>

<div data-mb-solution="ch105-ex04-answer" data-mb-for="ch105-ex04">

**105.4** 解。协方差是标量矩阵 $C=(2/3)$；数据 Gram 矩阵为
$$
G=\frac13\begin{pmatrix}1&0&-1\\0&0&0\\-1&0&1\end{pmatrix}.
$$
它的非零特征值为 $2/3$，对应单位特征向量可取 $v=(-1,0,1)^\top/\sqrt2$，而其余两个特征值为零。按 (105.4)，
$$
u=\frac{Yv}{\sqrt{3\cdot(2/3)}}=\frac{\sqrt2}{\sqrt2}=1.
$$
它是原一维协方差的单位特征向量，特征值仍为 $2/3$。此例也说明两个 Gram 侧矩阵的零特征值数可能不同：$G$ 阶数为三、含两个零特征值，而 $C$ 为可逆一阶矩阵。

</div>

<div data-mb-solution="ch105-ex05-answer" data-mb-for="ch105-ex05">

**105.5** 解。两个点的质心为 $(1,1)$，中心化点为 $(-1,0),(1,0)$。对 $U=\operatorname{span}(e_1)$，这两个中心化点都在 $U$ 内，故 $\mathcal E(U)=0$。经过质心的水平直线是 $y=1$，两原点都在其中，误差达到零。若改成 $y=0$，取仿射基点 $a=(0,0)$，每个点到该直线距离都是一，故总平方误差为二。由 (105.3)，
$$
\mathcal E(U)+2\|(I-P_U)(\bar x-a)\|^2
=0+2\|(0,1)\|^2=2.
$$
与直接计算一致，表明固定方向后，经过质心的仿射平移恰去除了这一额外误差项。

</div>

## 第一百零六章

<div data-mb-solution="ch106-ex01-answer" data-mb-for="ch106-ex01">

**106.1** 解。交叉矩阵 $M=YX^\top=Y$ 是一个正交矩阵。其 SVD 可取 $U=Y,\Sigma=I_2,V=I_2$，故 $Q_*=UV^\top=Y$。此时 $Q_*X=Y$，误差为零；也由公式
$$
\|X\|_F^2+\|Y\|_F^2-2(1+1)=2+2-4=0.
$$
且 $\det Y=1$，它是九十度旋转，所以已经满足只允许旋转的约束，无需额外修正。两个奇异值都正，又由定理 106.1 的唯一性说明，这个正交最优解是唯一的。

</div>

<div data-mb-solution="ch106-ex02-answer" data-mb-for="ch106-ex02">

**106.2** 解。$M=Y=\operatorname{diag}(-1,2)$，奇异值为 $2,1$。允许任意正交变换时，取 $Q=\operatorname{diag}(-1,1)$，最大迹为 $3$，而 $\|X\|_F^2+\|Y\|_F^2=2+5=7$，故最小误差 $7-2\cdot3=1$。该 $Q$ 行列式为 $-1$。在只允许旋转的约束下，最大迹减少 $2\sigma_{\min}=2$，成为一，所以最小误差为 $7-2=5$。取 $Q=I_2$ 即达到此值，因为 $\|I_2-Y\|_F^2=2^2+(-1)^2=5$。两种最优误差差值为四，恰等于 $4\sigma_{\min}$。

</div>

<div data-mb-solution="ch106-ex03-answer" data-mb-for="ch106-ex03">

**106.3** 解。两组数据列为 $X=(e_1,-e_1)$ 与 $Y=(e_2,-e_2)$，交叉矩阵 $M=2e_2e_1^\top$，奇异值为 $2,0$。取
$$
Q_+=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
Q_-=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
二者都正交，而且都把 $e_1$ 送到 $e_2$、把 $-e_1$ 送到 $-e_2$，故对齐误差均为零；前者行列式一、后者行列式负一，确实不同。因为最小奇异值为零，定向修正不会增加最优误差。矩阵 $M$ 秩一反映了输入并未约束正交变换在另一独立方向上的作用，所以两种符号都可选择。

</div>

<div data-mb-solution="ch106-ex04-answer" data-mb-for="ch106-ex04">

**106.4** 解。取 $Q=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$、$t=(2,3)^\top$，原点经变换到 $(2,3)$，第二点 $(1,0)$ 到 $(2,4)$，第三点 $(0,1)$ 到 $(1,3)$，恰为目标点。原质心为 $\bar x=(1/3,1/3)^\top$，目标质心为 $\bar y=(5/3,10/3)^\top$。计算
$$
\bar y-Q\bar x=(5/3,10/3)^\top-(-1/3,1/3)^\top=(2,3)^\top=t.
$$
因此平移符合 (106.5) 给出的最优平移公式；$Q$ 行列式为一，满足旋转约束。三个点全部精确对齐，所以最小平方误差为零，不可能有更小的值。

</div>

<div data-mb-solution="ch106-ex05-answer" data-mb-for="ch106-ex05">

**106.5** 解。$M=Y=\operatorname{diag}(3,2,-1)$，奇异值为 $3,2,1$，原数据范数平方和为 $3+(9+4+1)=17$。任意正交情形，取 $Q_-=\operatorname{diag}(1,1,-1)$，最大迹为 $6$，最小误差 $17-12=5$；直接差矩阵为 $\operatorname{diag}(-2,-1,0)$ 也给平方和五。其行列式为负一，故在旋转约束下需要修正最小奇异值方向。最大迹下降 $2\cdot1=2$，最小误差变为 $17-2\cdot4=9$；此值由 $Q_+=I_3$ 达到，因为 $I_3-Y=\operatorname{diag}(-2,-1,2)$ 的平方和为九。因此额外误差为 $9-5=4=4\sigma_m$，验证定理 106.2。

</div>

## 第一百零七章

<div data-mb-solution="ch107-ex01-answer" data-mb-for="ch107-ex01">

**107.1** 解。初始列长度为 $1,1,2\sqrt2$，故首选第三列，$q_1=(1,1)^\top/\sqrt2$。对前两列去掉 $q_1$ 投影后，残差分别为 $(1/2,-1/2)^\top$ 与 $(-1/2,1/2)^\top$，长度均为 $1/\sqrt2$。按约定次选第一列，得到 $q_2=(1,-1)^\top/\sqrt2$。此时两个单位向量张成整个二维空间，剩余列无残差，秩二。置换次序为 $(3,1,2)$，且
$$
Q=\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
R=\begin{pmatrix}2\sqrt2&1/\sqrt2&1/\sqrt2\\0&1/\sqrt2&-1/\sqrt2\end{pmatrix}.
$$
逐列计算 $Q^\top A\Pi$ 分别恰得 $R$ 对应列，并且其前两列形成具有正对角元的上三角矩阵。

</div>

<div data-mb-solution="ch107-ex02-answer" data-mb-for="ch107-ex02">

**107.2** 解。三列的长度分别为 $\sqrt5,2\sqrt5,\sqrt5$，第二列最大，所以首选 $a_2=(2,4)^\top$，归一化方向
$$
q_1=\frac{(2,4)^\top}{2\sqrt5}=\frac{(1,2)^\top}{\sqrt5}.
$$
第一列等于 $\sqrt5 q_1$，第三列等于 $-\sqrt5q_1$，因此它们对 $\operatorname{span}(q_1)$ 的投影正是自身，全部剩余残差为零。算法此时停止，精确秩为一。若其余列次序取原索引 $1,3$，则可写置换后分解 $Q=q_1$、$R=(2\sqrt5,\sqrt5,-\sqrt5)$，其乘积恢复置换后的所有向量而不需要额外正交方向。

</div>

<div data-mb-solution="ch107-ex03-answer" data-mb-for="ch107-ex03">

**107.3** 解。对角矩阵的列天然两两正交，选取某一坐标方向并不改变其余列的残差。因此选择次序为 $(1,2,3)$，主元长度依次 $4,2,1$。当 $k=1$ 时，投影保留第一列，残差为 $\operatorname{diag}(0,2,1)$，故平方 Frobenius 误差 $2^2+1^2=5$；(107.3) 中平方上界为 $(3-1)2^2=8$。当 $k=2$ 时只剩末列，平方误差 $1^2=1$，上界 $(3-2)1^2=1$。因此第一次界不锐、第二次恰达到等号。两种情形均与各自剩余最大残差长度一致。

</div>

<div data-mb-solution="ch107-ex04-answer" data-mb-for="ch107-ex04">

**107.4** 解。每个被真正选入的列都具有相对于此前列空间的正残差，因此不在此前所选列的张成中。故依次选择的 $k$ 列线性无关。又在第 $k$ 步后，所有未选列 $a_j$ 都有 $(I-P_k)a_j=0$，即 $a_j=P_k a_j\in U_k$；已选列也属于 $U_k$，故全部原矩阵列都在 $U_k$ 中。反之 $U_k$ 由其中 $k$ 列张成，属于原矩阵的列空间，因此两空间相同。由独立与张成，当前所选列构成列空间的一组基，原矩阵秩为 $k$。之后不存在新的独立方向，不应将残差零向量除以其零长度；正确步骤是直接停止。

</div>

<div data-mb-solution="ch107-ex05-answer" data-mb-for="ch107-ex05">

**107.5** 解。前两列长度均为一，第三列长度为 $6/5>1$，故贪心算法先选第三列，其方向为 $e_2$。投影近似为
$$
A_1=\begin{pmatrix}0&0&0\\0&0&6/5\end{pmatrix},
$$
残差平方和为 $1^2+1^2=2$，Frobenius 误差 $\sqrt2$。另一方面，$AA^\top=\operatorname{diag}(2,36/25)$，两个奇异值为 $\sqrt2,6/5$，其中 $\sqrt2>6/5$。由截断 SVD 的最优低秩定理，最佳秩一误差为 $6/5$，可取保留第一行的矩阵。由于 $6/5<\sqrt2$，贪心选列产生的近似并不是全局最佳秩一近似。该例区分了列选择的局部准则与 SVD 的全局最小误差准则。

</div>

## 第一百零八章

<div data-mb-solution="ch108-ex01-answer" data-mb-for="ch108-ex01">

**108.1** 解。第三列是前两列的和，且前两列线性无关，所以秩二。选前两行、前两列，有
$$
W=I_2,\qquad
C=\begin{pmatrix}1&0\\0&1\\1&1\end{pmatrix},\qquad
R=\begin{pmatrix}1&0&1\\0&1&1\end{pmatrix}.
$$
由于 $W^{-1}=I_2$，计算
$$
CW^{-1}R=CR
=\begin{pmatrix}1&0&1\\0&1&1\\1&1&2\end{pmatrix}=A.
$$
交叉块阶数正是原矩阵秩，故该恢复为精确分解而不是近似。右侧系数矩阵 $W^{-1}R=R$ 也明确显示，第三列是两个选列按系数 $1,1$ 线性组合得到。

</div>

<div data-mb-solution="ch108-ex02-answer" data-mb-for="ch108-ex02">

**108.2** 解。最大绝对值元素 $6$ 位于第二行第二列，故 $I=J=\{2\}$、$W=(6)$。取
$$
C=\binom46,\qquad R=(3\ \ 6),
$$
便有
$$
CW^{-1}R=\tfrac16\begin{pmatrix}12&24\\18&36\end{pmatrix}
=\begin{pmatrix}2&4\\3&6\end{pmatrix}=A.
$$
左行插值系数 $S=CW^{-1}=(2/3,1)^\top$，右列插值系数 $T=W^{-1}R=(1/2,1)$，每项绝对值均不超过一，符合最大体积选取的结论。所选交叉块具有原矩阵秩一，故恢复精确。

</div>

<div data-mb-solution="ch108-ex03-answer" data-mb-for="ch108-ex03">

**108.3** 解。选取 $W=(2)$ 后，有 $C=(2,1)^\top,R=(2,1)$，所以
$$
\widetilde A=CW^{-1}R=\begin{pmatrix}2&1\\1&1/2\end{pmatrix}.
$$
选定的第一行第一列都被精确重现。原矩阵其余分块为 $F=(1),D=(1),E=(3)$，Schur 补
$$
E-DW^{-1}F=(3)-(1)(1/2)(1)=(5/2).
$$
由差矩阵 $A-\widetilde A=\operatorname{diag}(0,5/2)$，其 Frobenius 范数为 $5/2$，恰等于 Schur 补的范数。因为原矩阵行列式为五、秩二，而所选块阶数仅为一，这次近似不可能精确。

</div>

<div data-mb-solution="ch108-ex04-answer" data-mb-for="ch108-ex04">

**108.4** 解。矩阵有两行，二阶子矩阵由选择两列得到。三种选择的行列式分别为
$$
\det\begin{pmatrix}2&0\\0&3\end{pmatrix}=6,\quad
\det\begin{pmatrix}2&1\\0&-3\end{pmatrix}=-6,\quad
\det\begin{pmatrix}0&1\\3&-3\end{pmatrix}=-3.
$$
最大绝对值是六，故可取前两列构成的 $W=\operatorname{diag}(2,3)$。第三列的插值系数由
$$
t=W^{-1}\binom{1}{-3}=\binom{1/2}{-1}
$$
得到，且绝对值分别为 $1/2$ 与 $1$，均不超过一。其余两列系数为两个标准基向量，这也符合定理 108.2 对每个系数的界。由于两个最大子式绝对值相同，最大体积选项并不唯一。

</div>

<div data-mb-solution="ch108-ex05-answer" data-mb-for="ch108-ex05">

**108.5** 解。原矩阵的两个非零一阶子式为 $1$ 和 $2$。先选 $W=(1)$，骨架近似为 $\widetilde A_1=\operatorname{diag}(1,0)$，差矩阵 $\operatorname{diag}(0,2)$，Frobenius 误差二。再选 $W=(2)$，相应骨架近似 $\widetilde A_2=\operatorname{diag}(0,2)$，差矩阵 $\operatorname{diag}(1,0)$，误差一。原矩阵奇异值为 $2,1$，故最佳秩一 Frobenius 误差为一，并由保留第二个奇异方向达到，恰是 $\widetilde A_2$。本例中最大体积交叉块正好产生全局最优近似；但这一计算只说明这个特定矩阵如此，不代表一般最大体积骨架都具有全局最优性。

</div>

## 第一百零九章

<div data-mb-solution="ch109-ex01-answer" data-mb-for="ch109-ex01">

**109.1** 解。$C=\begin{pmatrix}1&1\\1&3\end{pmatrix}$，$z=(2,-1)^\top$，则 $Cz=(1,-1)^\top$ 且 $\|z\|^2=5$。公式 (109.2) 给出
$$
\Delta_*=-\tfrac15\begin{pmatrix}2&-1\\-2&1\end{pmatrix}
=\begin{pmatrix}-2/5&1/5\\2/5&-1/5\end{pmatrix}.
$$
修正后系数列为 $(3/5,7/5)^\top$，右端为 $(6/5,14/5)^\top$，乘以固定参数二恰得到修正后的右端。平方 Frobenius 范数为 $(4+1+4+1)/25=2/5$，与 $\|Cz\|^2/\|z\|^2=2/5$ 一致。由每行 Cauchy–Schwarz 的等号条件，这就是固定参数时唯一最小修正。

</div>

<div data-mb-solution="ch109-ex02-answer" data-mb-for="ch109-ex02">

**109.2** 解。两列范数平方均为二，内积为一。因此
$$
C^\top C=\begin{pmatrix}2&1\\1&2\end{pmatrix}.
$$
最小特征值为一，最小特征向量可取 $(1,-1)^\top$，最后坐标不为零，故总体最小二乘最优参数 $x=1$。将 $z=(1,-1)^\top$ 代入得增广残差 $(0,1,-1)^\top$，故最优代价 $\|Cz\|^2/\|z\|^2=2/2=1$。普通最小二乘参数为
$$
x_{\rm LS}=A^\top b/(A^\top A)=1/2.
$$
两者确实不同。原因是总体最小二乘允许同时修正系数列和观测列，所最小化的目标是带分母 $1+x^2$ 的商，而不是只对残差平方最小化。

</div>

<div data-mb-solution="ch109-ex03-answer" data-mb-for="ch109-ex03">

**109.3** 解。增广矩阵是 $C=\operatorname{diag}(1,2)$，故 $C^\top C=\operatorname{diag}(1,4)$，最小特征值为一，其特征空间仅有 $(v,0)$ 形式的向量。所有最小特征向量的最后坐标都为零，故不能按 (109.5) 规范化成任何有限参数。直接计算，
$$
\frac{\|Ax-b\|^2}{1+x^2}
=\frac{x^2+4}{1+x^2}=1+\frac3{1+x^2}.
$$
每个有限 $x$ 的目标均严格大于一；取 $x_j=j$（$j=1,2,\ldots$），目标趋于一，证明下确界为一却不达到。这与定理的可达性判据完全一致。

</div>

<div data-mb-solution="ch109-ex04-answer" data-mb-for="ch109-ex04">

**109.4** 解。增广矩阵 $C=I_2$，所以 $C^\top C=I_2$，最小特征值为一，其特征空间是整个 $\mathbb R^2$。虽然其中有最后坐标为零的向量，但同时包含最后坐标非零的向量，因此定理的可达性条件满足。事实上任意有限参数 $x$ 都对应最小谱向量 $(x,-1)^\top$，且
$$
\frac{\|Ax-b\|^2}{1+x^2}=\frac{x^2+1}{1+x^2}=1.
$$
故全部实数 $x$ 都是总体最小二乘最优参数，最小代价为一，解明显不唯一。这个例子特别说明，当最小谱有重数时，只检查算法输出的某一个特征向量的最后坐标不能正确判断最小值是否达到。

</div>

<div data-mb-solution="ch109-ex05-answer" data-mb-for="ch109-ex05">

**109.5** 解。由于 $b=3A$，直接取 $x=3$，原方程 $Ax=b$ 已成立，所以选择 $E=0,f=0$ 可得到平方修正代价零。平方范数不能取负，因此这已是总体最小二乘最优值，且任何最优参数都必须给零修正（代价为零迫使两个扰动都为零），进而满足原方程 $Ax=b$。$A$ 的列非零，因此唯一解就是三。普通最小二乘同样可达到零残差，且只有这一个参数给零残差，故普通最小二乘与总体最小二乘解均为三。这是完全相容、无需纠正数据的情形。

</div>

## 第一百一十章

<div data-mb-solution="ch110-ex01-answer" data-mb-for="ch110-ex01">

**110.1** 解。$A^\top A=\operatorname{diag}(4,1)$，$A^\top b=(8,1)^\top$。带 $\alpha=1$ 的正规方程给出
$$
x_1=(4+1)^{-1}8=8/5,\qquad
x_2=(1+1)^{-1}1=1/2.
$$
故 $Ax_\alpha-b=(16/5-4,1/2-1)^\top=(-4/5,-1/2)^\top$。普通矩阵可逆，其最小二乘解为 $A^{-1}b=(2,1)^\top$，残差为零。相比之下，岭正则解在两个方向均缩减了参数，它并不追求零残差本身，而是在数据残差与参数长度的平方惩罚之间实现唯一的最优折中。

</div>

<div data-mb-solution="ch110-ex02-answer" data-mb-for="ch110-ex02">

**110.2** 解。$A^\top A=\operatorname{diag}(1,0)$，$A^\top b=(2,0)^\top$，所以
$$
x_\alpha=\operatorname{diag}(1/3,1/2)(2,0)^\top=(2/3,0)^\top.
$$
数据残差（按 $Ax-b$ 的符号）为 $(-4/3,-3)^\top$。普通最小二乘只能控制第一坐标残差，要求 $x_1=2$，第二参数任意；其中最小范数者是 $(2,0)^\top$。岭正则中第二方向的系数由正则化惩罚唯一取为零，即使原正规方程在这个方向奇异也无妨；第一方向则被正则化缩小。所以总体解唯一，但原本不可解释的第二观测残差三依旧无法消除。

</div>

<div data-mb-solution="ch110-ex03-answer" data-mb-for="ch110-ex03">

**110.3** 解。标量奇异值 $\sigma=2=\sqrt\alpha$。根据正规方程，
$$
x_\alpha=(2^2+4)^{-1}2\cdot3=6/8=3/4.
$$
从 $b$ 到 $x_\alpha$ 的线性响应系数为 $2/(4+4)=1/4$。定理的统一上界是 $1/(2\sqrt\alpha)=1/4$，恰等于该系数。由于取等条件正是 $\sigma=\sqrt\alpha$，此例说明这一不等式在一般矩阵空间中可达到。对任意标量扰动 $\eta$，解扰动恰为 $\eta/4$，因此其绝对值等于 (110.4) 所给的上界。

</div>

<div data-mb-solution="ch110-ex04-answer" data-mb-for="ch110-ex04">

**110.4** 解。此时 $A^\top A=\operatorname{diag}(9,1,0)$，$A^\top b=(9,2,0)^\top$，所以
$$
x_\alpha=\left(\frac9{9+\alpha},\frac2{1+\alpha},0\right)^\top.
$$
当 $\alpha\downarrow0$，它趋于 $(1,2,0)^\top$；当 $\alpha\to\infty$，它趋于零向量。普通最小二乘要求前两个方程尽量满足，$3x_1=3,x_2=2$，而第三观测残差无法解释，$x_3$ 任意。最小范数者恰为 $(1,2,0)^\top$，因此正则参数趋零的极限不是随便一个普通最小二乘解，而是其最小范数解。第三个零奇异方向一直取零，符合谱滤波公式。

</div>

<div data-mb-solution="ch110-ex05-answer" data-mb-for="ch110-ex05">

**110.5** 解。$A^\top A=\operatorname{diag}(1,1/10000)$，$A^\top b=(1,1/10000)^\top$，$\alpha=1/100=100/10000$，故
$$
x_\alpha=(100/101,1/101)^\top.
$$
普通逆给 $(1,1)^\top$。第一个方向的奇异值平方为一，所以相对于伪逆解的缩减系数为 $1/(1+1/100)=100/101$；第二方向的奇异值平方为 $1/10000$，缩减系数为 $(1/10000)/(1/10000+1/100)=1/101$。相同正则参数相对于第二奇异值平方更大，因此第二个方向被显著抑制，而第一方向几乎保留。这就是通过奇异值对响应进行滤波的具体效果。

</div>

## 第一百一十一章

<div data-mb-solution="ch111-ex01-answer" data-mb-for="ch111-ex01">

**111.1** 解。目标函数为
$$
(x_1-2)^2+\alpha(x_2-3)^2.
$$
由于 $\alpha>0$，两个非负项同时为零当且仅当 $x=(2,3)^\top$，所以这是唯一最小点，最小值零。矩阵 $A$ 的核为 $\operatorname{span}(e_2)$，矩阵 $L$ 的核为 $\operatorname{span}(e_1)$。虽然两个核均非零，但其交为零，因此共同核判据保证唯一性。还可计算正规方程矩阵 $\operatorname{diag}(1,\alpha)$，它正定可逆；右端为 $(2,3\alpha)^\top$，求解恰得到 $(2,3)^\top$。

</div>

<div data-mb-solution="ch111-ex02-answer" data-mb-for="ch111-ex02">

**111.2** 解。目标为 $(x_1-3)^2+4x_1^2$，与第二坐标无关。正规方程为
$$
\begin{pmatrix}5&0\\0&0\end{pmatrix}\binom{x_1}{x_2}
=\binom30.
$$
所以全部解为 $(3/5,t)^\top$（$t\in\mathbb R$）。因欧氏范数平方为 $9/25+t^2$，唯一最小欧氏范数解是 $(3/5,0)^\top$。两个矩阵的核都为 $\operatorname{span}(e_2)$，共同核恰是这一维子空间。因此任意两个最优解之差属于共同核，且加任意这样的向量既不改变数据拟合 $Ax$，也不改变惩罚映射 $Lx$，与定理 111.1 一致。

</div>

<div data-mb-solution="ch111-ex03-answer" data-mb-for="ch111-ex03">

**111.3** 解。因为 $\alpha=1,c=0$，系数矩阵与右端为
$$
A^\top A+L^\top L=\operatorname{diag}(2,5),\qquad
A^\top b=(2,5)^\top.
$$
因此最优参数为 $x=(1,1)^\top$。展开目标可以看出，两个坐标的惩罚量是 $x_1^2$ 和 $4x_2^2$，而数据残差分别为 $(x_1-2)^2$ 和 $(x_2-5)^2$。第二个坐标上由于权重平方为四，相比于不惩罚时的原值五缩减成一；第一个坐标从二缩减成一。两个惩罚强度实际是 $L^\top L$ 的对角元 $1,4$，而不是 $L$ 的条目本身。

</div>

<div data-mb-solution="ch111-ex04-answer" data-mb-for="ch111-ex04">

**111.4** 解。正规方程系数矩阵为
$$
G=\begin{pmatrix}2&1\\1&5\end{pmatrix},\qquad
Gx=\binom33.
$$
行列式为九，求解给 $x_*=(4/3,1/3)^\top$。原残差为 $x_1+x_2-3=-4/3$，惩罚向量为 $(4/3,2/3)^\top$。令 $h=(u,v)^\top$，则
$$
J(x_*+h)-J(x_*)=(u+v)^2+u^2+4v^2,
$$
因为展开的线性项为 $2(-4/3)(u+v)+2(4/3)u+2(2/3)(2v)=0$。这恰等于 $\|Ah\|^2+\|Lh\|^2$，且仅当 $u=v=0$ 时为零。因此核对了平方分解和唯一最优性。

</div>

<div data-mb-solution="ch111-ex05-answer" data-mb-for="ch111-ex05">

**111.5** 解。原正规方程为
$$
\operatorname{diag}(5,10)x=\operatorname{diag}(1,3)(5,10)^\top=(5,30)^\top,
$$
故 $x=(1,3)^\top$。另一方面 $T=(L^\top L)^{1/2}=\operatorname{diag}(2,1)$，$\widetilde A=A T^{-1}=\operatorname{diag}(1/2,3)$。在 $y=Tx$ 的坐标中使用普通岭方程，
$$
\operatorname{diag}(5/4,10)y=(5/2,30)^\top,
$$
所以 $y=(2,3)^\top$。再用 $T^{-1}y$ 恢复 $x=(1,3)^\top$，两种方法一致。这也证明改坐标确实将非等权的参数惩罚转为均匀的欧氏平方长度惩罚。

</div>

## 第一百一十二章

<div data-mb-solution="ch112-ex01-answer" data-mb-for="ch112-ex01">

**112.1** 解。目标为 $(x-2)^2+\alpha x^2$，正规方程 $(1+\alpha)x=2$，故
$$
x_\alpha=\frac{2}{1+\alpha},\quad
r(\alpha)=\frac{4\alpha^2}{(1+\alpha)^2},\quad
s(\alpha)=\frac{4}{(1+\alpha)^2}.
$$
因为 $\alpha/(1+\alpha)$ 对正参数严格增加而 $1/(1+\alpha)$ 严格减少，两者均正，所以相应平方函数分别严格增加和减少，与定理 112.1 相符。当 $\alpha\downarrow0$ 时 $x_\alpha\to2$（普通拟合的精确解）；当 $\alpha\to\infty$ 时 $x_\alpha\to0$（在 $\ker L=0$ 中唯一可选参数）。这也核对两个端点极限定理。

</div>

<div data-mb-solution="ch112-ex02-answer" data-mb-for="ch112-ex02">

**112.2** 解。目标为
$$
J_\alpha(x_1,x_2)=(x_1+x_2-1)^2+\alpha x_2^2.
$$
取 $(1,0)$ 时两项均为零，因此已达到任何参数下可能的最低目标值。由于 $\alpha>0$，若另一参数也最小，则第二项迫使 $x_2=0$，第一项再迫使 $x_1=1$。故唯一解对于所有 $\alpha>0$ 都恒为 $(1,0)^\top$，残差平方和惩罚平方始终为零。在这个例子中 $\ker A=\operatorname{span}((1,-1))$ 与 $\ker L=\operatorname{span}(e_1)$ 之交为零，确实满足唯一性条件，但两个单调函数仍是常数，说明 (112.1) 不能一般强化为严格单调。

</div>

<div data-mb-solution="ch112-ex03-answer" data-mb-for="ch112-ex03">

**112.3** 解。目标为 $(x_1-2)^2+(x_2-3)^2+\alpha x_1^2$，由正规方程得
$$
x_\alpha=(2/(1+\alpha),3)^\top.
$$
当 $\alpha\downarrow0$ 时 $x_\alpha\to(2,3)^\top=b$，即普通最小二乘的唯一解；当 $\alpha\to\infty$ 时 $x_\alpha\to(0,3)^\top$。这里 $L=(1\ \ 0)$，故 $\ker L$ 是第二坐标轴。若在该轴上拟合数据，第一坐标必须为零，而第二坐标最优取三，所得正是 $(0,3)^\top$。因为第二方向始终不受惩罚，增加参数不会缩减这个方向的拟合值，所以大参数极限不为零。

</div>

<div data-mb-solution="ch112-ex04-answer" data-mb-for="ch112-ex04">

**112.4** 解。普通最小二乘要求 $x_1=1$，而 $x_2$ 任意；其中最小欧氏范数解是 $(1,0)^\top$。但惩罚是 $S(x)=(x_1+x_2)^2$，在普通拟合解集中令 $x_2=-1$ 才使惩罚为零，故唯一最小惩罚解为 $(1,-1)^\top$。又 $\ker L=\operatorname{span}((1,-1))$，在这个空间内最小化 $(x_1-1)^2$ 的解也是 $(1,-1)^\top$。两项原目标均非负且该向量同时使二者为零；共同核为零，因此每个 $\alpha>0$ 的解都恒为 $(1,-1)^\top$。两个端点极限都等于这个向量，而非普通最小范数解。这表明零参数极限取决于惩罚的选择。

</div>

<div data-mb-solution="ch112-ex05-answer" data-mb-for="ch112-ex05">

**112.5** 解。约束等价于 $x\in[2-\rho,2+\rho]$。由于 $0\le\rho\le2$，区间的左端非负，它是离零最近的点，故使 $x^2$ 最小的唯一解为 $x=2-\rho$。加权目标的解由 112.1 知为 $x_\alpha=2/(1+\alpha)$。对 $0<\rho<2$，要求二者相等，解得
$$
\alpha=\frac{\rho}{2-\rho}>0.
$$
所以这种中间阈值确实由一个有限正权重实现。若 $\rho=0$，所需解为二，对应 $\alpha\downarrow0$；若 $\rho=2$，所需解为零，对应 $\alpha\to\infty$。两个端点都不由有限正参数给出，说明即使在最简单的情形，也不能不检查端点就声称所有阈值均对应有限正正则权重。

</div>

## 第一百一十三章

<div data-mb-solution="ch113-ex01-answer" data-mb-for="ch113-ex01">

**113.1** 解。依次代入 $k=0,1,2,3,4$，得到
$$
(s_0,s_1,s_2,s_3,s_4)=(4,5,7,11,19).
$$
对应 Hankel 方阵为 $H_{2,2}=\begin{pmatrix}4&5\\5&7\end{pmatrix}$，行列式为 $28-25=3$。它也等于两权重的乘积 $3\cdot1$ 再乘节点差平方 $(2-1)^2$。节点多项式为 $P(t)=(t-1)(t-2)=t^2-3t+2$，故 $s_{k+2}-3s_{k+1}+2s_k=0$，例如用前两项求第三项得到 $3\cdot5-2\cdot4=7$。因两个节点互异且权重均非零，前述最低阶定理保证此递推阶数二是最小的。

</div>

<div data-mb-solution="ch113-ex02-answer" data-mb-for="ch113-ex02">

**113.2** 解。依照约定，$s_0=4$，而所有 $k\ge1$ 时 $s_k=0$。所以
$$
H_{2,2}=\begin{pmatrix}4&0\\0&0\end{pmatrix},
$$
其秩为一；$H_{1,1}=(4)$ 非奇异。此时只有一个节点零、权重四，节点多项式为 $P(t)=t$，相应递推为 $s_{k+1}=0$ 对所有 $k\ge0$ 成立。按最低阶定理，不存在非零零阶常数递推，因为那会迫使整个序列恒零，违背 $s_0=4$。零节点在 $0^0=1$ 的约定下仍给出有效的 Vandermonde 列，故一般的秩与递推论证仍适用。

</div>

<div data-mb-solution="ch113-ex03-answer" data-mb-for="ch113-ex03">

**113.3** 解。$s_0=1-1=0,s_1=1-2=-1,s_2=1-4=-3$，故
$$
H_{2,2}=\begin{pmatrix}0&-1\\-1&-3\end{pmatrix},\qquad
\det H_{2,2}=-1.
$$
由节点与权重公式也得权重乘积 $1\cdot(-1)=-1$，节点差平方为一，故行列式为负一。矩阵实对称，但若正半定，其全部特征值都非负，行列式不可能严格为负，所以它不是正半定矩阵。由于行列式非零，其秩仍为二。这显示 Hankel 的 Vandermonde 因式分解只要求权重非零，并不自动赋予 Gram 正性。

</div>

<div data-mb-solution="ch113-ex04-answer" data-mb-for="ch113-ex04">

**113.4** 解。前两个 Hankel 矩阵为
$$
H_{1,1}=(0),\qquad H_{1,2}=(0\ \ -1),
$$
所以秩分别为零和一。上一题已求 $H_{2,2}$ 的行列式为 $-1$，故其秩二。隐藏模型有两个互异节点和非零权重，所以一旦两个方向尺寸都至少为二，Vandermonde 分解保证秩二；但是较小尺寸矩阵甚至可能因为权重抵消而退化得更严重，如这里的一阶方阵秩为零。定理中的尺寸条件是保证达到完整模型秩的一项充分条件，不能将该结论直接应用到不足尺寸的矩阵。

</div>

<div data-mb-solution="ch113-ex05-answer" data-mb-for="ch113-ex05">

**113.5** 解。若 $Q(t)=\sum_{j=0}^d q_jt^j\ne0$ 构成递推（$d\le r$），则对 $k=0,\ldots,r-1$，
$$
0=\sum_{j=0}^d q_j s_{k+j}
=\sum_{\ell=1}^r z_\ell^k c_\ell Q(z_\ell).
$$
这恰是以 $c_\ell Q(z_\ell)$ 为未知量的齐次 Vandermonde 方程，系数矩阵可逆，因此所有未知量为零。又权重 $c_\ell$ 不为零，所以 $Q$ 在每个 $z_\ell$ 处消失。节点互异且数目为 $r$，故其线性因子乘积 $P$ 整除 $Q$。由于 $P$ 次数为 $r$ 而 $Q$ 非零、次数不超过 $r$，只能有 $Q=\alpha P$（$\alpha\ne0$）。若 $Q$ 首一，则 $\alpha=1$，故最低阶首一递推唯一。

</div>

## 第一百一十四章

<div data-mb-solution="ch114-ex01-answer" data-mb-for="ch114-ex01">

**114.1** 解。Hankel 线性方程为
$$
\begin{pmatrix}4&5\\5&7\end{pmatrix}\binom{a_0}{a_1}
=\binom{-7}{-11}.
$$
其系数矩阵行列式为三，解得 $a_0=2,a_1=-3$。所以首一多项式 $P(t)=t^2-3t+2=(t-1)(t-2)$，根为 $1,2$ 且互异。前两个样本给出 Vandermonde 方程
$$
c_1+c_2=4,\qquad c_1+2c_2=5,
$$
故 $c_2=1,c_1=3$，二者非零。因此模型为 $s_k=3+2^k$。该模型预测下一项 $s_4=3+16=19$；亦可利用确认的递推得 $s_4=3\cdot11-2\cdot7=19$。两种方法结果一致。

</div>

<div data-mb-solution="ch114-ex02-answer" data-mb-for="ch114-ex02">

**114.2** 解。当 $r=1$，Hankel 方程为 $2a_0=-s_1=6$，得 $a_0=3$，因此 $P(t)=t+3$，唯一节点 $z=-3$。Vandermonde 方程是 $c=s_0$，得权重 $c=2$。所以
$$
s_k=2(-3)^k,\qquad s_2=2\cdot9=18.
$$
对应递推为 $s_{k+1}=-3s_k$，由 $s_0=2$ 得 $s_1=-6$，再得 $s_2=18$，满足全部条件。因为一阶 Hankel 方阵 $(2)$ 可逆，节点非重根且权重不为零，定理 114.1 保证该一节点模型唯一。

</div>

<div data-mb-solution="ch114-ex03-answer" data-mb-for="ch114-ex03">

**114.3** 解。给定样本形成
$$
H_{2,2}=\begin{pmatrix}1&1\\1&1\end{pmatrix},
\qquad \det H_{2,2}=0.
$$
若数据确由两个互异节点、各带非零权重的几何序列和生成，则由前一章的 Vandermonde 分解公式，该二阶方阵行列式必须是两个非零系数与非零节点差平方的乘积，不可能为零。因此题设二节点模型不相容。它可由单节点 $z=1$、非零权重 $c=1$ 实现，序列恒为一，一阶 Hankel 方阵 $(1)$ 非奇异且一阶递推为 $s_{k+1}=s_k$。这说明二阶矩阵奇异在此反映节点阶数设得过大。

</div>

<div data-mb-solution="ch114-ex04-answer" data-mb-for="ch114-ex04">

**114.4** 解。Hankel 方阵与方程为
$$
H_{2,2}=\begin{pmatrix}0&1\\1&2\end{pmatrix},\quad
\det H_{2,2}=-1,\quad
H_{2,2}\binom{a_0}{a_1}=\binom{-2}{-3}.
$$
第一行给 $a_1=-2$；第二行给 $a_0+2a_1=-3$，所以 $a_0=1$。故
$$
P(t)=t^2-2t+1=(t-1)^2.
$$
尽管 Hankel 方阵可逆、递推系数唯一，递推多项式却只有一个不同根，故由定理 114.1 不可能用两个互异简单节点且权重非零来实现这四项。序列 $s_k=k$ 确实满足 $s_{k+2}-2s_{k+1}+s_k=0$，说明二阶递推本身可存在；障碍在于重复根需要超出这里简单的几何序列和模型。

</div>

<div data-mb-solution="ch114-ex05-answer" data-mb-for="ch114-ex05">

**114.5** 解。第一多项式 $t^2-1$ 的根为 $1,-1$，取两个权重都等于 $1/2$，便有 $s_k=(1+(-1)^k)/2$，前四项为 $(1,0,1,0)$。第二多项式的根为 $a=(1+\sqrt5)/2,b=(1-\sqrt5)/2$，均非零且互异。由 $c_a+c_b=1$ 和 $c_a a+c_b b=0$ 得
$$
c_a=-\frac b{a-b},\qquad c_b=\frac a{a-b},
$$
二者非零。由于根满足 $z^2=z+1$，对应序列递推为 $s_{k+2}=s_{k+1}+s_k$，从最初两项 $1,0$ 得 $s_2=1,s_3=1$。两个模型前三项完全相同但第四项不同，因此只给三项样本时无法一般地在这两个二节点模型之间作唯一判别。

</div>

## 第一百一十五章

<div data-mb-solution="ch115-ex01-answer" data-mb-for="ch115-ex01">

**115.1** 解。根为二，重数二，所以解可写成
$$
s_k=c_0\,2^k+c_1b_{2,1}(k).
$$
在 $k=0$，第二项为零、第一项为 $c_0$，故 $c_0=1$；在 $k=1$，$b_{2,1}(1)=1$，所以 $5=2+c_1$、$c_1=3$。因此 $s_k=2^k+3k2^{k-1}$（$k=0$ 时第二项按定义为零）。直接递推因 $P=t^2-4t+4$ 而给出 $s_{k+2}=4s_{k+1}-4s_k$，于是 $s_2=4\cdot5-4\cdot1=16,s_3=4\cdot16-4\cdot5=44$，与显式式子的 $4+3\cdot2\cdot2=16$、$8+3\cdot3\cdot4=44$ 相同。

</div>

<div data-mb-solution="ch115-ex02-answer" data-mb-for="ch115-ex02">

**115.2** 解。节点零的重数为二、节点一的重数为一，所以基为 $b_{0,0},b_{0,1},b_{1,0}$。第三个是常数序列一，前两个是第零和第一位置的脉冲。设
$$
s_k=a\,b_{0,0}(k)+b\,b_{0,1}(k)+c.
$$
从 $k=2$ 的初值知 $c=5$；再由 $a+5=3,b+5=4$ 得 $a=-2,b=-1$。因此序列为 $(3,4,5,5,5,\ldots)$。多项式展开为 $t^3-t^2$，递推 $s_{k+3}=s_{k+2}$，验证了这一结果。零根的两项基只影响第零和第一项，使最初两个数据可独立于之后的恒定值变化。

</div>

<div data-mb-solution="ch115-ex03-answer" data-mb-for="ch115-ex03">

**115.3** 解。根 $-1$ 重数二，根 $2$ 重数一，所以设 $s_k=a(-1)^k+b\,b_{-1,1}(k)+c2^k$。初始三个条件是
$$
a+c=4,\qquad -a+b+2c=7,\qquad a-2b+4c=9.
$$
代入第一式 $a=4-c$，第二式给 $b=11-3c$；第三式变成 $-18+9c=9$，解得 $c=3,b=2,a=1$。所以
$$
s_k=(-1)^k+2b_{-1,1}(k)+3\cdot2^k.
$$
此时 $b_{-1,1}(3)=3$，故 $s_3=-1+6+24=29$。也可展开 $P(t)=(t+1)^2(t-2)=t^3-3t-2$，由递推 $s_3=3s_1+2s_0=21+8=29$，二者吻合。

</div>

<div data-mb-solution="ch115-ex04-answer" data-mb-for="ch115-ex04">

**115.4** 解。按零节点约定，三个序列分别是
$$
b_{0,0}=(1,0,0,0,\ldots),\quad
b_{0,1}=(0,1,0,0,\ldots),\quad
b_{0,2}=(0,0,1,0,\ldots).
$$
前向移位 $S$ 将一个序列的第 $k+1$ 项移到第 $k$ 项，因此 $Sb_{0,0}=0$、$Sb_{0,1}=b_{0,0}$、$Sb_{0,2}=b_{0,1}$。这恰是 (115.3) 在 $z=0$ 的 Jordan 链关系。在前三个坐标比较任意零线性组合的各系数，可知三个系数必须全为零，故这些序列线性无关；它们的张成空间也恰是三阶递推 $s_{k+3}=0$ 的解空间。

</div>

<div data-mb-solution="ch115-ex05-answer" data-mb-for="ch115-ex05">

**115.5** 解。$s_k=k=b_{1,1}(k)$，且 $b_{1,0}(k)=1$。由移位关系 $(S-I)b_{1,1}=b_{1,0}$、$(S-I)b_{1,0}=0$，所以 $(S-I)^2s=0$，对应首一多项式 $(t-1)^2=t^2-2t+1$，即 $s_{k+2}-2s_{k+1}+s_k=0$。若存在一阶首一递推 $s_{k+1}+a s_k=0$ 对所有 $k$ 成立，取 $k=0$，由于 $s_0=0,s_1=1$，便得到 $1+a\cdot0=0$，矛盾。序列非零也不可能有零阶非零递推。因此上述二阶递推确为最低阶。

</div>

## 第一百一十六章

<div data-mb-solution="ch116-ex01-answer" data-mb-for="ch116-ex01">

**116.1** 解。由形式几何级数，
$$
G(t)=\sum_{k=0}^\infty3(2t)^k=\frac3{1-2t}.
$$
分子次数零、分母次数一，二者互素且分母常数项为一，所以 (116.3) 得 $r_{\min}=\max(1,1)=1$。反转分母得到首一递推多项式 $P(z)=zQ(1/z)=z-2$。对应递推是 $s_{k+1}-2s_k=0$，直接代入 $s_k=3\cdot2^k$ 即成立。由于序列不恒零，不存在零阶首一递推，所以该一阶递推确实最低。

</div>

<div data-mb-solution="ch116-ex02-answer" data-mb-for="ch116-ex02">

**116.2** 解。由 $s_k=k=b_{1,1}(k)$ 和 (116.5)，
$$
G(t)=\frac{t}{(1-t)^2}.
$$
分子 $t$ 与分母互素，故最低阶为 $\max(2,1+1)=2$，最低次首一多项式为 $P(z)=z^2(1-1/z)^2=(z-1)^2$。其递推 $s_{k+2}=2s_{k+1}-s_k$，由初始项 $s_0=0,s_1=1$ 得 $s_2=2,s_3=3$，正是序列前四项。这里的分母重根对应几何方向一上带一次多项式的序列，与前一章的重复根基结论一致。

</div>

<div data-mb-solution="ch116-ex03-answer" data-mb-for="ch116-ex03">

**116.3** 解。有限支撑序列的形式生成函数是
$$
G(t)=1+2t+3t^2=\frac{N(t)}{Q(t)},\qquad
N(t)=1+2t+3t^2,\quad Q(t)=1.
$$
这已是约分表示，分子次数二、分母次数零。故最小阶数 $r_{\min}=\max(0,3)=3$，递推多项式 $P(z)=z^3$，唯一根零、重数三。它给出的递推为 $s_{k+3}=0$，恰从第 3 个索引开始全部为零，而前面三项可以不为零。分母常数并不意味着递推阶数零；因为分子本身非零，零阶递推会要求所有项为零，不符合给定数据。

</div>

<div data-mb-solution="ch116-ex04-answer" data-mb-for="ch116-ex04">

**116.4** 解。由 $1/(1-t)=1+t+t^2+\cdots$，乘以 $1+t$ 得
$$
G(t)=1+2t+2t^2+2t^3+\cdots.
$$
分子与分母均一次且互素，所以最低阶为 $\max(1,2)=2$，首一多项式 $P(z)=z^2(1-1/z)=z(z-1)$，根分别为零和一。相应递推为 $s_{k+2}=s_{k+1}$，从初始位置起成立。若一阶首一递推写成 $s_{k+1}=\lambda s_k$，用 $s_0=1,s_1=2$ 得 $\lambda=2$；再用 $s_1=2,s_2=2$ 得 $\lambda=1$，矛盾。所以虽然从第一索引以后是常数序列，但不能从零索引起用一阶递推描述。

</div>

<div data-mb-solution="ch116-ex05-answer" data-mb-for="ch116-ex05">

**116.5** 解。先消去公共因子 $1-t$，得到 $G(t)=1/(1-t)$，它对应常数序列 $(1,1,1,\ldots)$。约分后的分子次数零、分母次数一，所以最低阶为一，递推多项式为 $z-1$，即 $s_{k+1}=s_k$。若不约分，原分母 $(1-t)^2$ 可反转为 $(z-1)^2$，得到二阶关系 $s_{k+2}-2s_{k+1}+s_k=0$；常数序列确实也满足它。但这只是把已经成立的一阶递推进一步乘上一个 $(S-I)$，并不表示必须有两个独立的递推方向。最低阶定理要求先消去公共因子，故真正的最低阶为一而非二。

</div>

## 第一百一十七章

<div data-mb-solution="ch117-ex01-answer" data-mb-for="ch117-ex01">

**117.1** 解。这里 $T^*T=TT^*=9/25$，故两个缺陷矩阵均为 $(4/5)$，缺陷秩是 $d=1$。公式 (117.3) 给出
$$
U=\begin{pmatrix}3/5&4/5\\4/5&-3/5\end{pmatrix}.
$$
两列长度的平方均为 $9/25+16/25=1$，列内积为 $12/25-12/25=0$，故 $U^TU=I$，是实正交矩阵。取 $Jx=(x,0)$，其压缩为 $3/5$。定理 117.1 要求任意补全维数至少为 $n+d=1+1=2$，而这里的构造恰为二维，所以已达最小维数。

</div>

<div data-mb-solution="ch117-ex02-answer" data-mb-for="ch117-ex02">

**117.2** 解。$T$ 为实对角矩阵，$T^*T=TT^*=\operatorname{diag}(1,1/4)$，所以
$$
D_T=D_{T^*}=\operatorname{diag}(0,\sqrt3/2),\qquad d=1.
$$
最小维数为 $n+d=3$。第一坐标已经保长度，将它固定，只在第二坐标与新增的第三坐标之间做标量补全即可：
$$
U=\begin{pmatrix}
1&0&0\\
0&1/2&\sqrt3/2\\
0&\sqrt3/2&-1/2
\end{pmatrix}.
$$
后两列各为单位向量且互相正交，第一列与它们也正交，因此 $U$ 实正交。以 $J(x_1,x_2)=(x_1,x_2,0)$ 嵌入，左上 $2\times2$ 块正是 $T$。

</div>

<div data-mb-solution="ch117-ex03-answer" data-mb-for="ch117-ex03">

**117.3** 解。直接乘法得到
$$
T^*T=\begin{pmatrix}0&0\\0&1\end{pmatrix},
\quad TT^*=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$
因此 $D_T=\operatorname{diag}(1,0)$，而 $D_{T^*}=\operatorname{diag}(0,1)$，二者不同。这反映 $T$ 的输入方向与输出方向并不相同：第一输入方向被全部消去，第二输入方向被映到第一输出方向。再计算
$$
TD_T=\begin{pmatrix}0&0\\0&0\end{pmatrix}
=D_{T^*}T.
$$
故即使两缺陷矩阵不同、矩阵 $T$ 也不正规，(117.2) 的交叉关系仍成立。两个缺陷秩均为一，且 $T$ 是收缩。

</div>

<div data-mb-solution="ch117-ex04-answer" data-mb-for="ch117-ex04">

**117.4** 解。取 $K=\mathbb R^2\oplus\mathbb R^2$，令
$$
U=\begin{pmatrix}0&I_2\\I_2&0\end{pmatrix}
$$
交换两个二维坐标组。它满足 $U^T=U$、$U^2=I_4$，故实正交，对 $Jx=(x,0)$ 的压缩为零矩阵。由于 $T=0$，有 $I_2-T^*T=I_2$，缺陷秩 $d=2$。任何相应酉扩张都必须有至少 $n+d=4$ 维，所以三维空间不能容纳所需的两个相互独立的额外损失方向。上述四维构造达到最小维数。

</div>

<div data-mb-solution="ch117-ex05-answer" data-mb-for="ch117-ex05">

**117.5** 解。额外空间为零意味着 $\dim K=n$。由等距条件知 $J$ 此时是保持内积的双射，因此 $J^{-1}=J^*$，$T=J^*UJ$ 与酉矩阵 $U$ 酉相似，遂为酉矩阵；亦可由维数下界得到 $d=0$，即 $T^*T=I$。可逆性只意味着所有奇异值严格为正，不意味着它们等于一。若至少一个奇异值小于一，$I-T^*T$ 有正特征值，因此 $d\ge1$，额外维数至少为一。例如可逆的标量 $T=(1/2)$ 仍须二维补全。两种性质不可混淆。

</div>

## 第一百一十八章

<div data-mb-solution="ch118-ex01-answer" data-mb-for="ch118-ex01">

**118.1** 解。取 $Jx=(x,0,0)$，定义 $U(x,y,z)=(z,x,y)$，即
$$
U=\begin{pmatrix}0&0&1\\1&0&0\\0&1&0\end{pmatrix}.
$$
这是坐标轮换，所以实正交。对 $Jx$ 一次作用得 $(0,x,0)$，二次作用得 $(0,0,x)$；二者第一坐标均为零，因此 $J^*UJ=J^*U^2J=0=T=T^2$。三次作用返回 $(x,0,0)$，故 $J^*U^3J=1$，不等于 $T^3=0$。这里 $n=1,d=1$，$m=2$ 的最小维数为 $3$，确由该轮换实现。

</div>

<div data-mb-solution="ch118-ex02-answer" data-mb-for="ch118-ex02">

**118.2** 解。上一章已知缺陷秩为一，故 $n=2,d=1,m=3$，最小维数为 $2+3=5$。取五维坐标 $(a,b,e_1,e_2,e_3)$，将上一章的三维补全作用于 $(a,b,e_3)$，然后按 (118.2) 排列，得到
$$
U(a,b,e_1,e_2,e_3)=
(a,\ b/2+\sqrt3 e_3/2,\ \sqrt3 b/2-e_3/2,\ e_1,e_2).
$$
这由一个标量正交补全、固定的第一坐标和余下坐标置换构成，因此实正交。从 $(a,b,0,0,0)$ 出发，前三次作用取用的旧末坐标均为零，所以原二维坐标分别成为 $(a,b/2),(a,b/4),(a,b/8)$，恰为 $T,T^2,T^3$ 的作用。维数达到定理下界。

</div>

<div data-mb-solution="ch118-ex03-answer" data-mb-for="ch118-ex03">

**118.3** 解。$I-T^*T=\operatorname{diag}(1,0)$，故 $d=1$，最小维数为 $2+2=4$。取 $J(a,b)=(a,b,0,0)$ 和实坐标轮换
$$
U(a,b,e_1,e_2)=(b,e_2,a,e_1).
$$
这保持长度、且是方阵，故实正交。一次作用 $UJ(a,b)=(b,0,a,0)$，压缩为 $(b,0)=T(a,b)$；二次作用得 $(0,0,b,a)$，压缩为 $(0,0)=T^2(a,b)$。因此前二次幂满足要求；下界已证明没有更低维数的酉扩张能够同时实现两个压缩。此例中第三步可能发生回流，正好说明有限步要求的意义。

</div>

<div data-mb-solution="ch118-ex04-answer" data-mb-for="ch118-ex04">

**118.4** 解。秩亏意味着 $\ker T$ 非零。任取 $x\in\ker T$，则 $(I-T^*T)x=x$，所以缺陷秩 $d\ge\dim\ker T\ge1$。若固定有限维空间 $K$ 中的酉矩阵能够正确压缩全部非负整数次幂，对任意正整数 $m$ 它都是 $m$ 步酉扩张。定理 118.2 给出 $\dim K\ge n+md\ge n+m\dim\ker T$。右侧随 $m$ 无界增长，与 $\dim K$ 有限矛盾。因此不存在这样的固定有限维扩张。给定步数 $m$ 时，所需额外维数的精确最小值为 $md$，至少是 $m\dim\ker T$。

</div>

<div data-mb-solution="ch118-ex05-answer" data-mb-for="ch118-ex05">

**118.5** 解。取 $T$ 的二步酉扩张 $(K,J,U)$。则
$$
I+T+T^2=J^*(I+U+U^2)J.
$$
压缩不增加算子范数，而酉矩阵的谱在单位圆上，所以由 (118.5) 得
$$
\|I+T+T^2\|_2\le\max_{|z|=1}|1+z+z^2|\le1+1+1=3.
$$
当 $z=1$ 时标量上界达到，且取收缩 $T=I$ 时 $I+T+T^2=3I$，算子范数恰为三。此证明只要求 $T$ 是收缩；谱分解施加于扩张 $U$ 而非 $T$，故不需要原矩阵正规。

</div>

## 第一百一十九章

<div data-mb-solution="ch119-ex01-answer" data-mb-for="ch119-ex01">

**119.1** 解。合成矩阵与框架算子为
$$
F=\begin{pmatrix}1&0&1\\0&1&0\end{pmatrix},
\qquad S=FF^{\mathsf T}=\operatorname{diag}(2,1).
$$
最优框架界为 $A=1,B=2$。典范对偶为 $g_1=g_3=e_1/2,\ g_2=e_2$。取 $x=(4,3)^{\mathsf T}$，原框架分析系数 $F^{\mathsf T}x=(4,3,4)^{\mathsf T}$，以典范对偶合成得到 $(4/2+4/2,3)^{\mathsf T}=x$；对偶分析系数 $G^{\mathsf T}x=(2,3,2)^{\mathsf T}$，用原框架合成也是 $x$。后一组系数是最小范数表示系数，即 $F^{\mathsf T}S^{-1}x$。其范数平方为 $4+9+4=17$，与 $x^{\mathsf T}S^{-1}x=8+9$ 一致。

</div>

<div data-mb-solution="ch119-ex02-answer" data-mb-for="ch119-ex02">

**119.2** 解。此时
$$
F=\begin{pmatrix}1&0&1\\0&1&1\end{pmatrix},\qquad
S=\begin{pmatrix}2&1\\1&2\end{pmatrix},\qquad
S^{-1}=\tfrac13\begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
$$
故 $g_1=(2,-1)^{\mathsf T}/3,\ g_2=(-1,2)^{\mathsf T}/3,\ g_3=(1,1)^{\mathsf T}/3$。对指定的 $x$，有 $S^{-1}x=(1,0)^{\mathsf T}$，最小范数表示系数是 $F^{\mathsf T}S^{-1}x=(1,0,1)^{\mathsf T}$，合成为 $e_1+(e_1+e_2)=x$。另一种恢复用 $F^{\mathsf T}x=(2,1,3)^{\mathsf T}$，计算 $2g_1+g_2+3g_3=(2,1)^{\mathsf T}$，同样得到 $x$。

</div>

<div data-mb-solution="ch119-ex03-answer" data-mb-for="ch119-ex03">

**119.3** 解。利用上一题的 $F,S^{-1}$，直接乘法得
$$
P=F^{\mathsf T}S^{-1}F
=\tfrac13\begin{pmatrix}2&-1&1\\-1&2&1\\1&1&2\end{pmatrix}.
$$
令 $v=(1,1,-1)^{\mathsf T}$，则 $P=I_3-vv^{\mathsf T}/3$，且 $\|v\|^2=3$。因 $vv^{\mathsf T}/3$ 是到直线 $\mathbb R v$ 的正交投影，$P$ 是到该直线正交补的正交投影，秩为二，核为 $\mathbb R(1,1,-1)^{\mathsf T}$。也可直接看出 $Fv=0$，故这条直线正是系数冗余方向 $\ker F$；对其正交补投影会保留合成后的向量同时去掉冗余系数。

</div>

<div data-mb-solution="ch119-ex04-answer" data-mb-for="ch119-ex04">

**119.4** 解。可取 $h_1=e_1,\ h_2=e_2,\ h_3=0$。零向量可以包含在有限框架中，只要整个向量族仍生成原空间，本例前两个向量已经生成。对每个 $x=(a,b)^{\mathsf T}$，
$$
(f_1^{\mathsf T}x)h_1+(f_2^{\mathsf T}x)h_2+(f_3^{\mathsf T}x)h_3
=ae_1+be_2=x,
$$
所以它是对偶框架。它得到的表示系数为 $(a,b,0)^{\mathsf T}$，而典范系数为 $(a/2,b,a/2)^{\mathsf T}$。当 $a\ne0$，两组范数平方分别为 $a^2+b^2$ 与 $a^2/2+b^2$，后者严格更小。对偶的自由来自向系数中加入核方向，不能改变最小范数解的唯一性。

</div>

<div data-mb-solution="ch119-ex05-answer" data-mb-for="ch119-ex05">

**119.5** 解。两个向量的张成空间维数至多是二，故在 $\mathbb R^3$ 中存在非零向量 $x$ 与两者都正交。于是 $\sum_{j=1}^2|f_j^{\mathsf T}x|^2=0$，而 $A\|x\|^2>0$ 对任意 $A>0$ 都成立，框架下界无法成立。三个标准基向量显然组成 Parseval 框架，其算子为 $I_3$，上下界均为一。但三个向量未必张成三维空间，例如三个向量皆取 $e_1$ 就不是框架。因此向量数量至少等于维数只是必要条件，精确的充要条件是生成整个空间。

</div>

## 第一百二十章

<div data-mb-solution="ch120-ex01-answer" data-mb-for="ch120-ex01">

**120.1** 解。每个标准方向出现两次，故 $S=2I_2$，该向量族为紧框架，紧常数为二。归一化后的向量为
$$
\widehat f_1=\widehat f_3=e_1/\sqrt2,\qquad
\widehat f_2=\widehat f_4=e_2/\sqrt2.
$$
对任意 $(a,b)^{\mathsf T}$，四项分析系数分别为 $a/\sqrt2,b/\sqrt2,a/\sqrt2,b/\sqrt2$，平方和为 $a^2+b^2$，故 Parseval 恒等式成立。每个归一化向量长度平方为 $1/2$，即维数与向量数之比 $2/4$，符合 (120.2)。

</div>

<div data-mb-solution="ch120-ex02-answer" data-mb-for="ch120-ex02">

**120.2** 解。先有 $FF^{\mathsf T}=I_2$，所以该框架为 Parseval 框架。Gram 矩阵为
$$
Q=F^{\mathsf T}F=\tfrac12
\begin{pmatrix}
1&0&1&0\\0&1&0&1\\1&0&1&0\\0&1&0&1
\end{pmatrix}.
$$
它的作用是 $(a,b,c,d)\mapsto((a+c)/2,(b+d)/2,(a+c)/2,(b+d)/2)$。从此公式可直接看出 $Q^2=Q$，矩阵又实对称，故是正交投影。其像为 $\{(u,v,u,v):u,v\in\mathbb R\}$，核为 $\{(u,v,-u,-v):u,v\in\mathbb R\}$，二者是相互正交的二维子空间。

</div>

<div data-mb-solution="ch120-ex03-answer" data-mb-for="ch120-ex03">

**120.3** 解。单位方向为 $u=(1,1,1)^{\mathsf T}/\sqrt3$，故投影 $Q=uu^{\mathsf T}$。每个标准向量 $\varepsilon_j$ 都满足 $u^{\mathsf T}\varepsilon_j=1/\sqrt3$，因而投影为 $u/\sqrt3$。将直线按单位方向 $u$ 识别为 $\mathbb R$，三者坐标均为 $1/\sqrt3$，其分析系数平方和为 $3|x/\sqrt3|^2=x^2$。合成矩阵 $F=(1,1,1)/\sqrt3$ 满足 $FF^{\mathsf T}=1$，Gram 矩阵为
$$
F^{\mathsf T}F=\tfrac13
\begin{pmatrix}1&1&1\\1&1&1\\1&1&1\end{pmatrix},
$$
恰为原来的投影 $Q$。

</div>

<div data-mb-solution="ch120-ex04-answer" data-mb-for="ch120-ex04">

**120.4** 解。根据习题 120.2，原分析空间的正交补由 $(1,0,-1,0)^{\mathsf T}/\sqrt2$ 与 $(0,1,0,-1)^{\mathsf T}/\sqrt2$ 张成。这两个向量已经正交归一，故可取
$$
G=\tfrac1{\sqrt2}\begin{pmatrix}
1&0&-1&0\\
0&1&0&-1
\end{pmatrix}.
$$
直接计算得 $GG^{\mathsf T}=I_2$，所以其列构成互补 Parseval 框架。另有 $FG^{\mathsf T}=0$。将 $F,G$ 堆叠为四阶方阵后，四行正交归一，因而整个矩阵正交，四列也正交归一。其列 Gram 矩阵正是 $F^{\mathsf T}F+G^{\mathsf T}G=I_4$，验证互补恒等式。

</div>

<div data-mb-solution="ch120-ex05-answer" data-mb-for="ch120-ex05">

**120.5** 解。若 $m=n$，合成矩阵 $F$ 是方阵，且 Parseval 条件 $FF^*=I_n$ 使它可逆，逆为 $F^*$，于是 $F^*F=I_n$。此条件恰表示列向量两两正交且各有单位长度，它们共有 $n$ 项，构成正交归一基。若 $m>n$ 且向量等长，设长度为 $\ell$，由 (120.2) 得 $m\ell^2=n$。因为 $n<m$，$\ell=\sqrt{n/m}<1$。这并不表示其分析算子不保长度：整体的能量由多个较短的框架方向共同承担，仍满足 Parseval 恒等式。

</div>

## 第一百二十一章

<div data-mb-solution="ch121-ex01-answer" data-mb-for="ch121-ex01">

**121.1** 解。原框架算子 $FF^{\mathsf T}=\operatorname{diag}(4,9)$，最优界是 $A=4,B=9$。扰动 $E=\operatorname{diag}(-1/2,1/2)$ 的算子范数为 $\varepsilon=1/2<\sqrt A=2$。由 (121.1) 得新框架界
$$
(2-1/2)^2=9/4,\qquad(3+1/2)^2=49/4.
$$
新合成矩阵是 $\widetilde F=\operatorname{diag}(3/2,7/2)$，所以其框架算子 $\widetilde F\widetilde F^{\mathsf T}=\operatorname{diag}(9/4,49/4)$。两个特征值分别正是上述下界和上界，说明本例的估计在两端同时达到，都是最优界。

</div>

<div data-mb-solution="ch121-ex02-answer" data-mb-for="ch121-ex02">

**121.2** 解。计算 $FF^{\mathsf T}=\operatorname{diag}(2,4)$，最小特征值 $A=2$。由定理 121.2，距离为 $\sqrt2$。取最小特征向量 $u=e_1$，则 $v=F^{\mathsf T}u/\sqrt2=(1,0,1)^{\mathsf T}/\sqrt2$，相应秩一扰动为
$$
E=-\sqrt2\,uv^{\mathsf T}=\begin{pmatrix}-1&0&-1\\0&0&0\end{pmatrix}.
$$
其范数是 $\sqrt2$，因为非零的唯一一行长度为 $\sqrt2$。且 $F+E=\begin{pmatrix}0&0&0\\0&2&0\end{pmatrix}$，所有列都垂直于 $e_1$，不能生成 $\mathbb R^2$。所以确实达到最小失效距离。

</div>

<div data-mb-solution="ch121-ex03-answer" data-mb-for="ch121-ex03">

**121.3** 解。Parseval 框架的原最优界为 $A=B=1$。把各列扰动组成矩阵 $E$，则
$$
\varepsilon=\|E\|_2\le\|E\|_F
=\left(\sum_j\|e_j\|^2\right)^{1/2}<1/2.
$$
因此 (121.1) 给出严格正的下界 $(1-\varepsilon)^2>1/4$ 和上界 $(1+\varepsilon)^2<9/4$。可统一取合法框架界 $1/4$ 与 $9/4$。推导只用原框架界、总扰动平方和及三角不等式，其中没有依赖 $n$ 或 $m$ 的系数。因此只要这个总平方和小于 $1/4$，该界在不同有限维数下均成立。

</div>

<div data-mb-solution="ch121-ex04-answer" data-mb-for="ch121-ex04">

**121.4** 解。原框架算子为 $(1)$，典范对偶 $G=(1)$。新合成矩阵为 $\widetilde F=(1-\delta)$，因为 $0\le\delta<1$，它不为零，仍是框架。新算子是 $\widetilde S=(1-\delta)^2$，典范对偶为 $\widetilde G=(1/(1-\delta))$。所以精确差值范数为
$$
\|\widetilde G-G\|_2=\frac1{1-\delta}-1=\frac{\delta}{1-\delta}.
$$
当 $\delta\to1^-$ 时，此值趋于无穷大，而新框架下界 $(1-\delta)^2$ 趋零。它说明在接近失去生成性的临界扰动时，典范对偶确可能大幅变化；当 $\delta=1$ 时新矩阵为零，已不存在典范对偶框架。

</div>

<div data-mb-solution="ch121-ex05-answer" data-mb-for="ch121-ex05">

**121.5** 解。原 $A=B=1$。因为 $\varepsilon\le1/4$，所以 $\alpha\ge3/4$，$C=2\varepsilon+\varepsilon^2\le9/16$。代入 (121.4) 得
$$
\|\widetilde G-G\|_2\le
\frac{1/4}{9/16}+\frac{9/16}{9/16}
=\frac49+1=\frac{13}9.
$$
本例更特殊：$\widetilde F=I_n+E$ 是可逆方阵，故 $\widetilde G=(\widetilde F^*)^{-1}$，而 $G=I_n$。由 $(I+E^*)^{-1}-I=-(I+E^*)^{-1}E^*$，结合 $\|(I+E^*)x\|\ge(1-\varepsilon)\|x\|$，得
$$
\|\widetilde G-G\|_2\le\frac{\varepsilon}{1-\varepsilon}\le\frac13.
$$
这也是合法的更紧维数无关上界，利用了方阵可逆这一额外结构。

</div>

## 第一百二十二章

<div data-mb-solution="ch122-ex01-answer" data-mb-for="ch122-ex01">

**122.1** 解。这里 $S=\operatorname{diag}(2,1)$，$S^{-1}=\operatorname{diag}(1/2,1)$。因此 $\ell_1=\ell_2=1/2,\ \ell_3=1$，其和为二，符合迹恒等式。由单列判据，第一、第二列均可单独删去，第三列不可删去。若删第一列，剩余向量为 $(e_1,e_2)$，新算子为 $I_2$，新杠杆值都是一；也可用 (122.6) 验证第二列新值为 $1/2+(1/2)^2/(1-1/2)=1$，第三列新值为 $1+0=1$。所以删去任一重复的第一方向后，另一列对于剩余框架已不可缺少。

</div>

<div data-mb-solution="ch122-ex02-answer" data-mb-for="ch122-ex02">

**122.2** 解。原框架算子 $S=2I_2$，归一化后的各列都是原列的 $1/\sqrt2$ 倍。因 $R_1=\{1,3\}$ 对应两个正交方向，
$$
B_{R_1}^*B_{R_1}=\tfrac12 I_2,\qquad
\rho_{R_1}=1/2.
$$
所以删除后仍构成框架，定理给下界 $A(1-\rho)=2(1-1/2)=1$，与真实算子 $I_2$ 一致。若 $R_2=\{1,2\}$，则
$$
B_{R_2}^*B_{R_2}=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$
其特征值为零、一，$\rho_{R_2}=1$，因此删除后不是框架。这时只剩两列 $e_2$，确实不能生成第一坐标。

</div>

<div data-mb-solution="ch122-ex03-answer" data-mb-for="ch122-ex03">

**122.3** 解。原框架算子及逆分别为
$$
S=\begin{pmatrix}2&1\\1&2\end{pmatrix},\quad
S^{-1}=\tfrac13\begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
$$
第三列 $f=(1,1)^{\mathsf T}$，故 $S^{-1}f=(1,1)^{\mathsf T}/3$，$\ell_3=f^{\mathsf T}S^{-1}f=2/3<1$。代入 (122.5)，
$$
(S-ff^{\mathsf T})^{-1}
=\tfrac13\begin{pmatrix}2&-1\\-1&2\end{pmatrix}
+\tfrac13\begin{pmatrix}1&1\\1&1\end{pmatrix}
=I_2.
$$
直接删去第三列后，剩下两列 $e_1,e_2$，新框架算子即 $I_2$，其逆亦为 $I_2$。两种计算吻合。

</div>

<div data-mb-solution="ch122-ex04-answer" data-mb-for="ch122-ex04">

**122.4** 解。等长 Parseval 框架满足 $S=I_n$，故每列杠杆值等于各列长度平方，均为 $n/m$。若删去任意 $r$ 列，且 $1\le r\le m$、$rn<m$，则待删集合 $R$ 的杠杆值之和为 $rn/m<1$。由组删除充分条件，$\rho_R\le rn/m<1$，所以保留框架。原最优界 $A=B=1$，定理 122.1 给出统一下界 $1-rn/m>0$，即剩余向量分析系数平方和至少是 $(1-rn/m)\|x\|^2$。若 $r=0$，未删向量，直接取下界一，公式仍成立。

</div>

<div data-mb-solution="ch122-ex05-answer" data-mb-for="ch122-ex05">

**122.5** 解。原标量框架算子为 $S=1^2+1^2=2$，两列的初始杠杆值均为 $1/2<1$。删去第一列后，剩余的第二列的新杠杆值由 (122.6) 得
$$
\ell'_2=\frac12+\frac{|1\cdot(1/2)\cdot1|^2}{1-1/2}
=1.
$$
因此第二列现在不可再删。直接计算亦知删除一列后算子为 $1$，剩余非零向量生成一维空间；若再删除第二列，则剩余族为空、算子为零，不能生成原一维空间。若错误地沿用初始杠杆值 $1/2$ 来作第二次删除，就会得出错误结论。

</div>

## 第一百二十三章

<div data-mb-solution="ch123-ex01-answer" data-mb-for="ch123-ex01">

**123.1** 解。$A^kx_0=(4^k,2^{k+1})^{\mathsf T}$，与第 $k$ 个归一化迭代向量方向相同。因此 $\tan\theta_k=2^{k+1}/4^k=2\cdot2^{-k}$。理论谱比为 $\rho=2/4=1/2$，初始角度正切为二，故 (123.2) 达等号。利用方向比，
$$
r(x_k)=\frac{4+2(4\cdot4^{-k})}{1+4\cdot4^{-k}}
=\frac{4+8\cdot4^{-k}}{1+4\cdot4^{-k}}.
$$
因而 $4-r(x_k)=8\cdot4^{-k}/(1+4\cdot4^{-k})$，随着 $k$ 增长趋于零，并满足定理中的二阶角度估计。

</div>

<div data-mb-solution="ch123-ex02-answer" data-mb-for="ch123-ex02">

**123.2** 解。对 $k\ge1$，归一化迭代向量为
$$
x_k=\frac{((-3)^k,1)^{\mathsf T}}{\sqrt{9^k+1}}.
$$
偶数项趋于 $e_1$，奇数项趋于 $-e_1$，所以整个向量序列不收敛。但与目标直线 $\mathbb R e_1$ 的角度正切为 $3^{-k}$，趋零，因此直线收敛。Rayleigh 商为
$$
r(x_k)=\frac{-3\cdot9^k+1}{9^k+1}\longrightarrow -3.
$$
符号交替不影响 Rayleigh 商，因为各分量在该商中以平方进入。此例符合严格模谱隙条件而不符合不加相位调整的向量收敛说法。

</div>

<div data-mb-solution="ch123-ex03-answer" data-mb-for="ch123-ex03">

**123.3** 解。三个特征值到 $\mu=5/2$ 的距离分别为 $3/2,1/2,7/2$。最近的唯一特征值为三，对应目标 $e_2$。理论角度收敛比为 $(1/2)/(3/2)=1/3$。逆矩阵为
$$
(A-\mu I)^{-1}=\operatorname{diag}(-2/3,2,2/7).
$$
故第 $k$ 步方向与 $((-2/3)^k,2^k,(2/7)^k)^{\mathsf T}$ 相同，也即与 $((-1/3)^k,1,(1/7)^k)^{\mathsf T}$ 相同。其与 $e_2$ 的角度正切等于 $\sqrt{3^{-2k}+7^{-2k}}\le\sqrt2\cdot3^{-k}$，与定理 123.3 的初始角度正切 $\sqrt2$ 和谱比 $1/3$ 一致。

</div>

<div data-mb-solution="ch123-ex04-answer" data-mb-for="ch123-ex04">

**123.4** 解。从给定初值出发，对 $k\ge1$ 有
$$
x_k=\frac{(1,(-1)^k)^{\mathsf T}}{\sqrt2}.
$$
所以第1、3等奇数步方向取 $(1,-1)^{\mathsf T}$，第2、4等偶数步方向取 $(1,1)^{\mathsf T}$。两个方向连其对应直线都不同，因此直线不收敛。每一步 Rayleigh 商都是 $1\cdot(1/2)-1\cdot(1/2)=0$，并不等于矩阵任一特征值。这里两个特征值的模都等于一，不满足严格优势模 $\rho<1$ 的条件，故不能应用定理 123.1 来推出单目标收敛。

</div>

<div data-mb-solution="ch123-ex05-answer" data-mb-for="ch123-ex05">

**123.5** 解。残差为
$$
e=(A-\nu I)x=(-6/5,4/5)^{\mathsf T},\qquad
\|e\|=\frac{\sqrt{52}}5=\frac{2\sqrt{13}}5.
$$
$\nu=4$ 与两个真实特征值的距离分别为二、一，最近者为五，距离一不超过 $2\sqrt{13}/5$。目标以外的特征值二与 $\nu$ 的距离是 $\gamma=2$，故残差证书给 $\sin\angle(x,\mathbb R e_2)\le\sqrt{13}/5$。真实正弦为第一坐标绝对值 $3/5$，确小于该上界。可见这既提供了某个真实谱值邻近的证书，也在已指定的目标和分离距下给出方向误差估计。

</div>

## 第一百二十四章

<div data-mb-solution="ch124-ex01-answer" data-mb-for="ch124-ex01">

**124.1** 解。矩阵的两个正交单位特征向量可取 $(2,1)^{\mathsf T}/\sqrt5$ 与 $(-1,2)^{\mathsf T}/\sqrt5$，于是取旋转矩阵
$$
Q=\tfrac1{\sqrt5}\begin{pmatrix}2&-1\\1&2\end{pmatrix}.
$$
两列的特征值分别为五、零，故 $Q^{\mathsf T}MQ=\operatorname{diag}(5,0)$。其 $\cos\theta=2/\sqrt5,\sin\theta=1/\sqrt5$，所以 $\cos2\theta=3/5,\sin2\theta=4/5$，也满足 (124.2)。原非对角能量为 $2\cdot2^2=8$；旋转后非对角元素为零，能量恰下降八，符合 (124.3)。

</div>

<div data-mb-solution="ch124-ex02-answer" data-mb-for="ch124-ex02">

**124.2** 解。最大非对角元素是 $A_{12}=3$，旋转第一、第二坐标平面，取 $\theta=\pi/4$。对应矩阵的左上二阶块变为 $\operatorname{diag}(5,-1)$，而原来与第三坐标相连的行对 $(1,1)$ 右乘 $R_{\pi/4}$ 得 $(\sqrt2,0)$。所以
$$
A'=\begin{pmatrix}5&0&\sqrt2\\0&-1&0\\\sqrt2&0&4\end{pmatrix}.
$$
原能量为 $2(3^2+1^2+1^2)=22$，新能量为 $2(\sqrt2)^2=4$。两者差 $18=2\cdot3^2$，吻合精确下降式。虽然一个其余非对角元素从一增至 $\sqrt2$，整体能量仍大幅下降。

</div>

<div data-mb-solution="ch124-ex03-answer" data-mb-for="ch124-ex03">

**124.3** 解。$n=4$，每步能量比例不超过 $1-2/(4\cdot3)=5/6$。故 $\Phi(A_k)\le12(5/6)^k$，要保证它不超过 $1/4$，只需 $(5/6)^k\le1/48$，即
$$
k\ge \frac{\log48}{\log(6/5)}.
$$
右侧约为 $21.23$，取上整为 $22$ 步，便是该估计给出的充分步数上界。由谱值证书 (124.6)，能量不超过 $1/4$ 时排序后各特征值的误差至多为 $1/2$。所以不能把能量值 $1/4$ 直接当成谱值误差；若要求后者至多 $1/4$，需保证能量不超过 $1/16$。

</div>

<div data-mb-solution="ch124-ex04-answer" data-mb-for="ch124-ex04">

**124.4** 解。全体非对角元素平方和为 $10^{-6}$，由 (124.6) 知排序后对角元的统一特征值误差上界为 $\sqrt{10^{-6}}=10^{-3}$。对于指定第 $i$ 列，由 (124.7) 的等式可直接求残差范数
$$
\|Av_{k,i}-(A_k)_{ii}v_{k,i}\|
=\sqrt{4\times10^{-8}}=2\times10^{-4}.
$$
后者是一个具体近似特征对的残差，其值只由该列非对角元素决定；前者是全部排序谱值的统一误差上界，二者没有必然相等的理由，此例局部残差还明显较小。

</div>

<div data-mb-solution="ch124-ex05-answer" data-mb-for="ch124-ex05">

**124.5** 解。设 $A'=Q^{\mathsf T}AQ$，其中 $Q$ 正交。由迹的循环性，$\operatorname{tr}A'=\operatorname{tr}(AQQ^{\mathsf T})=\operatorname{tr}A$。又有
$$
\|A'\|_F^2=\operatorname{tr}((A')^{\mathsf T}A')
=\operatorname{tr}(Q^{\mathsf T}A^{\mathsf T}AQ)
=\operatorname{tr}(A^{\mathsf T}A)=\|A\|_F^2.
$$
而 $\|A\|_F^2=\sum_i A_{ii}^2+\Phi(A)$，新矩阵也有同样的分解。两者相减，得到
$$
\sum_i(A'_{ii})^2-\sum_i A_{ii}^2
=\Phi(A)-\Phi(A')=2A_{pq}^2.
$$
因此保持迹和总平方和的同时，把对应的非对角能量恰转入对角元素平方和中。

</div>

## 第一百二十五章

<div data-mb-solution="ch125-ex01-answer" data-mb-for="ch125-ex01">

**125.1** 解。目标空间为 $\operatorname{span}(e_1,e_2)$。第 $k$ 步的列空间由 $5^ke_1+e_3$ 与 $3^ke_2$ 张成，等价于由 $e_1+5^{-k}e_3,e_2$ 张成。因此 $Z_k=(5^{-k},0)$，其算子范数为 $5^{-k}$。由 (125.5) 得
$$
\|P_{M_k}-P_M\|_2=\frac{5^{-k}}{\sqrt{1+5^{-2k}}}.
$$
理论谱比为 $b/a=1/3$，初始图映射范数为一，因此通用上界为 $3^{-k}$。实际误差更小，反映此初始空间的偏差仅混合第一特征方向与第三方向，而第二方向原本就是准确的，通常上界必须同时照顾最坏方向。

</div>

<div data-mb-solution="ch125-ex02-answer" data-mb-for="ch125-ex02">

**125.2** 解。取 $Q_0=(e_1,e_3)$，目标特征基 $U_1=(e_1,e_2)$，故
$$
C_1=U_1^*Q_0=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$
该矩阵秩为一，不可逆，原空间在目标空间中缺少第二方向。由于 $A^ke_1=5^ke_1$、$A^ke_3=e_3$，每步的列空间都仍为 $\operatorname{span}(e_1,e_3)$，不可能产生 $e_2$ 分量。与目标空间投影之差为 $\operatorname{diag}(0,-1,1)$，算子范数恒等于一。即使矩阵本身有严格谱模间隙，缺失的目标重叠也会使迭代失败。

</div>

<div data-mb-solution="ch125-ex03-answer" data-mb-for="ch125-ex03">

**125.3** 解。两个目标特征值为 $4,-4$，模相同；其余特征值为一。目标整体与其余空间间的严格模谱比为 $1/4<1$，仍满足定理 125.1。列空间由 $4^ke_1+e_3$ 与 $(-4)^ke_2$ 张成，等价于由 $e_1+4^{-k}e_3,e_2$ 张成。故 $Z_k=(4^{-k},0)$，投影差范数为
$$
\frac{4^{-k}}{\sqrt{1+4^{-2k}}}\longrightarrow0.
$$
第二基向量的符号交替并不改变它所在直线，也不改变整个二维空间。这说明目标内部的重复模不会影响目标子空间的收敛。

</div>

<div data-mb-solution="ch125-ex04-answer" data-mb-for="ch125-ex04">

**125.4** 解。可选第 $k$ 步的正交归一基为
$$
q_1=\frac{e_1+5^{-k}e_3}{\sqrt{1+5^{-2k}}},\qquad q_2=e_2.
$$
二者对应的坐标支撑不相交，所以 $q_1^*Aq_2=0$。压缩矩阵为
$$
H=\operatorname{diag}\left(\frac{5+5^{-2k}}{1+5^{-2k}},3\right).
$$
第一项从 $k=0$ 时的三开始增大趋近五，第二项始终等于三。按非降顺序配对，目标特征值三的误差为零，五的误差为 $4\cdot5^{-2k}/(1+5^{-2k})$。这又验证了 Ritz 值的误差是图映射范数的二阶量。

</div>

<div data-mb-solution="ch125-ex05-answer" data-mb-for="ch125-ex05">

**125.5** 解。谱比为 $b/a=1/2$，初始图映射范数为二，故第五步的图映射范数满足 $\|Z_5\|_2\le2(1/2)^5=1/16$。由 (125.5)，空间投影差范数不超过 $1/16$。Ritz 值的逐项误差根据 (125.6) 不超过
$$
2\|A\|_2\|Z_5\|_2^2\le 2\cdot8\cdot(1/16)^2=1/16.
$$
这两个上界在本题数值下碰巧相等，但一般随迭代步数增加，前者按一阶谱比衰减，后者按平方后的谱比衰减，因此并非同一种误差。

</div>

## 第一百二十六章

<div data-mb-solution="ch126-ex01-answer" data-mb-for="ch126-ex01">

**126.1** 解。第一列长度为 $\sqrt{10}$，可取正交单位列 $(3,1)^{\mathsf T}/\sqrt{10}$ 和 $(-1,3)^{\mathsf T}/\sqrt{10}$。计算得到
$$
Q=\tfrac1{\sqrt{10}}\begin{pmatrix}3&-1\\1&3\end{pmatrix},\quad
R=Q^{\mathsf T}A=\tfrac1{\sqrt{10}}\begin{pmatrix}10&6\\0&8\end{pmatrix}.
$$
故第一次迭代为
$$
RQ=\tfrac1{10}\begin{pmatrix}36&8\\8&24\end{pmatrix}.
$$
新迹为 $36/10+24/10=6$，新行列式为 $(36\cdot24-64)/100=8$。原矩阵迹等于六、行列式等于 $9-1=8$，二者均保持。原因是 $RQ=Q^{\mathsf T}AQ$ 与原矩阵正交相似。

</div>

<div data-mb-solution="ch126-ex02-answer" data-mb-for="ch126-ex02">

**126.2** 解。$A$ 已是正对角矩阵，正对角元的 QR 分解为 $Q_0=I_3,\ R_0=A$，交换因子后仍是 $A$。归纳得到每一步 $A^{(k)}=\operatorname{diag}(1,2,3)$。它没有按降序变成 $\operatorname{diag}(3,2,1)$。定理按降序选取的第一特征向量 $u_1=e_3$，而初始第一坐标方向 $E_1=e_1$，故 $U_1^*E_1=e_3^*e_1=0$，初始重叠矩阵不可逆。即便严格正谱条件满足，也不能忽略所有维数的初始重叠假设。

</div>

<div data-mb-solution="ch126-ex03-answer" data-mb-for="ch126-ex03">

**126.3** 解。取单位特征向量 $u_1=(1,1)^{\mathsf T}/\sqrt2,\ u_2=(1,-1)^{\mathsf T}/\sqrt2$，特征值分别为三、一。由 $e_1=(u_1+u_2)/\sqrt2$ 得
$$
A^ke_1=(3^ku_1+u_2)/\sqrt2.
$$
命题 126.1 告诉我们，$V_k$ 的第一列与这个向量张成相同直线。因此与目标 $\mathbb R u_1$ 的角度正切为 $3^{-k}$，正好对应 $\lambda_2/\lambda_1=1/3$ 的谱比。其角度趋零；这也直接解释了第一累计正交方向如何逼近最大特征方向，而不必对每个 QR 因子做显式乘法。

</div>

<div data-mb-solution="ch126-ex04-answer" data-mb-for="ch126-ex04">

**126.4** 解。若 $A^{(k)}=D$ 为正对角矩阵，$Q_k=I_n$、$R_k=D$ 已构成对角元为正的 QR 分解，由唯一性这就是规定的 QR 分解。因此 $A^{(k+1)}=R_kQ_k=D$，归纳得后续所有矩阵皆为 $D$。由每步是酉相似变换，$D$ 与初始矩阵 $A$ 具有相同的特征多项式；而对角矩阵的特征多项式为 $\prod_{i=1}^n(t-D_{ii})$。故其对角元素包含原矩阵的全部特征值（计重数），尽管在没有额外假设时它们未必按大小排序。

</div>

<div data-mb-solution="ch126-ex05-answer" data-mb-for="ch126-ex05">

**126.5** 解。设端点投影差为零，即 $P_{k,0}=P_0=0,\ P_{k,n}=P_n=I_n$。利用定理 126.2 的投影表达式，
$$
\|v_{k,i}v_{k,i}^*-u_iu_i^*\|_2
\le\|P_{k,i}-P_i\|_2+\|P_{k,i-1}-P_{i-1}\|_2
\le 2\eta.
$$
令 $D_i=v_{k,i}v_{k,i}^*-u_iu_i^*$，它为 Hermitian，且秩至多二。对它作谱分解 $D_i=\sum_{j=1}^{l}d_j w_jw_j^*$，其中 $l\le2$、$|d_j|\le2\eta$、$w_j$ 为单位向量，得
$$
|(A^{(k)})_{ii}-\lambda_i|
=|\operatorname{tr}(AD_i)|
\le\sum_{j=1}^{l}|d_j||w_j^*Aw_j|
\le4\eta\|A\|_2.
$$
这给出了所有固定列指标 $i$ 的统一对角元误差上界；当 $\eta=0$ 时两秩一投影相同，相应误差确为零。

</div>

## 第一百二十七章

<div data-mb-solution="ch127-ex01-answer" data-mb-for="ch127-ex01">

**127.1** 解。$b=(1,1,0)^{\mathsf T}$，$Ab=(1,2,0)^{\mathsf T}$，$A^2b=(1,4,0)^{\mathsf T}$。前两个向量独立，张成第一、第二坐标平面，而第三个与它们满足 $A^2b=3Ab-2b$。该平面对 $A$ 不变，故 $\dim\mathcal K_1=1$、$\dim\mathcal K_k=2$ 对 $k\ge2$ 成立，停止位置为 $s=2$。关系给出最低次首一消失多项式 $p(z)=z^2-3z+2=(z-1)(z-2)$；因前两项独立，不存在一次非零关系，所以次数二确为最低。第三个特征值不必包含在与此特定初值相关的多项式中。

</div>

<div data-mb-solution="ch127-ex02-answer" data-mb-for="ch127-ex02">

**127.2** 解。初始 $q_1=e_1$。第一步 $Aq_1=e_2$，$h_{11}=0$，残差为 $e_2$，所以 $h_{21}=1,q_2=e_2$。第二步 $Aq_2=e_3$，它与前两基向量都正交，$h_{12}=h_{22}=0$、$h_{32}=1,q_3=e_3$。第三步 $Aq_3=0$，残差为零，过程停止，$s=3$。全部压缩为
$$
H_3=\begin{pmatrix}0&0&0\\1&0&0\\0&1&0\end{pmatrix}.
$$
其非零元素只有第一条次对角线上的两个一。三个基已张成整个三维空间，压缩矩阵与原矩阵相同。

</div>

<div data-mb-solution="ch127-ex03-answer" data-mb-for="ch127-ex03">

**127.3** 解。初始 $q_1=e_1$，$Aq_1=(2,1)^{\mathsf T}$。第一步系数 $h_{11}=2$，正交化残差 $w_1=e_2$，故 $h_{21}=1,q_2=e_2$。压缩矩阵 $H_1=(2)$，取单位标量 $y=1$，得到 Ritz 值 $\nu=2$ 与原向量 $x=e_1$。由 (127.4) 得残差范数 $h_{21}|e_1^*y|=1$。直接计算 $Ae_1-2e_1=e_2$ 也得范数一。该 Ritz 值不是真实特征值，因为原矩阵特征值为三和一；在一维尚未生成不变空间时，压缩特征值只是近似值。

</div>

<div data-mb-solution="ch127-ex04-answer" data-mb-for="ch127-ex04">

**127.4** 解。$Q_2=(e_1,e_2)$，$H_2=\begin{pmatrix}0&0\\1&0\end{pmatrix}$。对 $f(z)=1+2z$，有
$$
f(A)b=e_1+2e_2,\qquad
Q_2f(H_2)e_1=Q_2(1,2)^{\mathsf T}=e_1+2e_2,
$$
且 $\|b\|=1$，验证 (127.5)。若改用 $f(z)=z^2$，则原向量 $A^2b=e_3$，但 $H_2^2=0$，右侧变成零。因此次数 $k=2$ 时公式已经可能失效，因为新的方向 $e_3$ 不属于二维 Krylov 空间。这正是次数上限 $k-1$ 的意义。

</div>

<div data-mb-solution="ch127-ex05-answer" data-mb-for="ch127-ex05">

**127.5** 解。取可对角化矩阵的特征基 $u_1,\ldots,u_n$，对应互异特征值 $\lambda_i$，并写 $b=\sum_i c_i u_i$，其中每个 $c_i\ne0$。若存在关系 $\sum_{j=0}^{n-1}a_jA^jb=0$，令 $p(z)=\sum_{j=0}^{n-1}a_jz^j$，则该关系等价于 $\sum_i c_i p(\lambda_i)u_i=0$。由特征基独立性，$c_i p(\lambda_i)=0$，故每个 $p(\lambda_i)=0$。一个非零次数至多 $n-1$ 的多项式不能有 $n$ 个互异根，故 $p=0$，全部系数为零。这证明前 $n$ 个幂向量独立，命题 127.1 得 $s=n$，由定理 127.2 Arnoldi 恰在第 $n$ 步停止。

</div>

## 第一百二十八章

<div data-mb-solution="ch128-ex01-answer" data-mb-for="ch128-ex01">

**128.1** 解。第一步 $q_1=e_1$，$\alpha_1=2$，$w_1=Ae_1-2e_1=e_2$，故 $\beta_1=1,q_2=e_2$。第二步 $\alpha_2=2$，
$$
w_2=Ae_2-\beta_1e_1-\alpha_2e_2=(e_1+2e_2)-e_1-2e_2=0.
$$
所以 $\beta_2=0$，过程停止。所得
$$
Q_2=I_2,\qquad T_2=\begin{pmatrix}2&1\\1&2\end{pmatrix}.
$$
由 $AQ_2=A=Q_2T_2$ 可见已是精确不变空间压缩；$T_2$ 和原矩阵的特征值相同，都为三和一。

</div>

<div data-mb-solution="ch128-ex02-answer" data-mb-for="ch128-ex02">

**128.2** 解。对初始单位向量 $q_1=(1,1)^{\mathsf T}/\sqrt2$，有
$$
\alpha_1=q_1^{\mathsf T}Aq_1=(1+3)/2=2,\qquad
w_1=Aq_1-2q_1=(-1,1)^{\mathsf T}/\sqrt2.
$$
故 $T_1=(2)$、$\beta_1=1$、$q_2=w_1$。唯一一阶 Ritz 值为二，取 $y=1$，其残差范数由 (128.4) 为 $\beta_1|y|=1$，与直接计算相同。由 Hermitian 谱邻近证书，至少一个真实特征值在 $[2-1,2+1]=[1,3]$ 内。本例真实特征值一和三都恰落在区间端点，说明证书的半径可达到真实最短谱距离。

</div>

<div data-mb-solution="ch128-ex03-answer" data-mb-for="ch128-ex03">

**128.3** 解。两个真实谱点一、三在初始向量中的权重均为 $1/2$，所以
$$
m_0=1,\qquad m_1=(1+3)/2=2,\qquad
m_2=(1^2+3^2)/2=5.
$$
上一题得到 $T_1=(2)$，其相应压缩矩为 $1,2,4$。当 $k=1$ 时保证匹配的次数是 $0\le p\le 2k-1=1$，确在前两个矩成立；在次数 $p=2=2k$ 时，真实矩为五而压缩矩为四，已经不相等。故没有附加条件时不能普遍将定理的次数范围扩大到 $2k$。

</div>

<div data-mb-solution="ch128-ex04-answer" data-mb-for="ch128-ex04">

**128.4** 解。第一步 $\alpha_1=2$，$w_1=(-1,0,1)^{\mathsf T}/\sqrt3$、$\beta_1=\sqrt{2/3}$，故 $q_2=(-1,0,1)^{\mathsf T}/\sqrt2$。第二步 $\alpha_2=(1+3)/2=2$，再计算
$$
w_2=Aq_2-\beta_1q_1-2q_2
=(1,-2,1)^{\mathsf T}/(3\sqrt2),\qquad
\beta_2=1/\sqrt3.
$$
因此
$$
T_2=\begin{pmatrix}2&\sqrt{2/3}\\\sqrt{2/3}&2\end{pmatrix}.
$$
真实矩为 $m_2=(1+4+9)/3=14/3$ 与 $m_3=(1+8+27)/3=12$。直接乘法得 $e_1^*T_2^2e_1=4+2/3=14/3$、$e_1^*T_2^3e_1=8+3\cdot2\cdot(2/3)=12$，均与原矩匹配，确覆盖到次数三，即 $2k-1$。

</div>

<div data-mb-solution="ch128-ex05-answer" data-mb-for="ch128-ex05">

**128.5** 解。设 $T_ky=\theta y$，列向量坐标为 $y_1,\ldots,y_k$。若 $k>1$，第一行给 $\beta_1y_2=(\theta-\alpha_1)y_1$，因为 $\beta_1>0$，$y_2$ 由 $y_1$ 唯一确定。对于任意 $2\le j<k$，第 $j$ 行可写成
$$
\beta_jy_{j+1}=(\theta-\alpha_j)y_j-\beta_{j-1}y_{j-1}.
$$
每个 $\beta_j>0$，所以其余坐标由 $y_1$ 依次唯一确定；若首坐标为零，全部坐标都零。因此特征空间维数至多为一，且每个非零特征向量首坐标非零。实对称矩阵可正交对角化，几何重数等于代数重数，故其每个特征值都简单。每个归一化特征向量的权重 $|y_1|^2$ 严格为正。当 $k=1$ 时只含一个特征值、权重为一，结论直接成立。

</div>

## 第一百二十九章

<div data-mb-solution="ch129-ex01-answer" data-mb-for="ch129-ex01">

**129.1** 解。$\mathcal K_1=\operatorname{span}(b)$，候选向量为 $x=\gamma b$，故残差是 $(1-2\gamma,1-\gamma)^{\mathsf T}$。最小化平方和
$$
(1-2\gamma)^2+(1-\gamma)^2=5\gamma^2-6\gamma+2,
$$
得到 $\gamma=3/5$。在复数系数情形同样最小，因为虚部只会增加 $5|\operatorname{Im}\gamma|^2$。于是 $x_1=(3/5,3/5)^{\mathsf T}$，$r_1=(-1/5,2/5)^{\mathsf T}$。$Ab=(2,1)^{\mathsf T}$，内积 $r_1^{\mathsf T}Ab=-2/5+2/5=0$，验证最小残差正交条件。残差范数平方为 $1/5$。

</div>

<div data-mb-solution="ch129-ex02-answer" data-mb-for="ch129-ex02">

**129.2** 解。$q_1=(1,1)^{\mathsf T}/\sqrt2$，初始残差范数 $\beta=\sqrt2$。第一步 Arnoldi 有 $h_{11}=q_1^{\mathsf T}Aq_1=3/2$，残差 $(1,-1)^{\mathsf T}/(2\sqrt2)$，故 $h_{21}=1/2,q_2=(1,-1)^{\mathsf T}/\sqrt2$。因此 $\overline H_1=(3/2,1/2)^{\mathsf T}$，小型最小二乘为
$$
\min_y\left[(\sqrt2-3y/2)^2+(y/2)^2\right].
$$
最优系数为 $y=(3\sqrt2/2)/(9/4+1/4)=3\sqrt2/5$，故 $x_1=Q_1y=(3/5,3/5)^{\mathsf T}$，与上一题直接极小化吻合。

</div>

<div data-mb-solution="ch129-ex03-answer" data-mb-for="ch129-ex03">

**129.3** 解。初始残差为 $e_2$，第一步候选 $x=\gamma e_2$，故 $Ax=\gamma(1,1)^{\mathsf T}$，残差 $(-\gamma,1-\gamma)^{\mathsf T}$。其范数平方最小值在 $\gamma=1/2$ 处达到（复数系数的虚部只会增加平方和），且最优残差为 $(-1/2,1/2)^{\mathsf T}$，范数为 $1/\sqrt2$。第二步空间由 $e_2$ 与 $Ae_2=e_1+e_2$ 张成，已等于 $\mathbb R^2$，故包含真实解
$$
A^{-1}e_2=(-1,1)^{\mathsf T}.
$$
代入矩阵显然得 $(-1+1,1)^{\mathsf T}=e_2$。所以第二步 GMRES 精确求解，残差为零。

</div>

<div data-mb-solution="ch129-ex04-answer" data-mb-for="ch129-ex04">

**129.4** 解。若 $r_0=0$，初始向量已经是精确解；以下设 $r_0\ne0$，且 $Ar_0=\lambda r_0$。可逆性保证 $\lambda\ne0$。候选向量 $x_0+\lambda^{-1}r_0$ 属于 $x_0+\mathcal K_1$，其残差
$$
b-A(x_0+\lambda^{-1}r_0)=r_0-\lambda^{-1}Ar_0=0.
$$
因此它就是唯一的一步 GMRES 最小点。相应的候选多项式是 $p(z)=1-z/\lambda$，满足 $p(0)=1,\deg p=1$，且 $p(A)r_0=0$。同时 Arnoldi 在第一步已检测到 $\mathcal K_1$ 为不变空间，和上述结论一致。

</div>

<div data-mb-solution="ch129-ex05-answer" data-mb-for="ch129-ex05">

**129.5** 解。区间端点 $a=2,c=6$，选择
$$
p(z)=\left(1-\frac{2z}{2+6}\right)^5=(1-z/4)^5.
$$
它满足次数五及 $p(0)=1$。当 $z\in[2,6]$，有 $|1-z/4|\le 1/2$，所以 $\max_{z\in[2,6]}|p(z)|\le(1/2)^5=1/32$。由 (129.5) 得五步时 $\|r_5\|_2\le\|r_0\|_2/32$，即残差相对范数不超过 $1/32$。这个估计对谱在区间内的任意正定 Hermitian 矩阵及任意初始残差成立，不表示真实五步误差一定恰等于该上界。

</div>

## 第一百三十章

<div data-mb-solution="ch130-ex01-answer" data-mb-for="ch130-ex01">

**130.1** 解。$r_0=b$ 且 $p_0=r_0$。分子 $\|r_0\|^2=2$，分母 $p_0^{\mathsf T}Ap_0=3$，故 $\alpha_0=2/3$。从 (130.2) 得
$$
x_1=(2/3,2/3)^{\mathsf T},\qquad
r_1=(1,1)^{\mathsf T}-(4/3,2/3)^{\mathsf T}
=(-1/3,1/3)^{\mathsf T}.
$$
因为 $r_1^{\mathsf T}r_0=0$，所以 $r_1$ 垂直于 $\mathcal K_1=\operatorname{span}(r_0)$。由能量最优条件 (130.1)，该 $x_1$ 是初始仿射直线上的能量最优近似，而不必是最小欧氏残差的那一个近似。

</div>

<div data-mb-solution="ch130-ex02-answer" data-mb-for="ch130-ex02">

**130.2** 解。$\|r_1\|^2=2/9$，$\|r_0\|^2=2$，故 $\beta_0=1/9$。于是
$$
p_1=r_1+\beta_0 p_0=(-2/9,4/9)^{\mathsf T}.
$$
计算 $p_0^{\mathsf T}Ap_1=-4/9+4/9=0$，两个方向确为 $A$ 正交。又 $p_1^{\mathsf T}Ap_1=2(4/81)+16/81=24/81=8/27$，故
$$
\alpha_1=\frac{2/9}{8/27}=\frac34,\qquad
x_2=x_1+\alpha_1p_1=(1/2,1)^{\mathsf T}.
$$
直接相乘得 $Ax_2=(1,1)^{\mathsf T}=b$，故残差为零。在二维空间中第二步终止，符合定理 130.1。

</div>

<div data-mb-solution="ch130-ex03-answer" data-mb-for="ch130-ex03">

**130.3** 解。 $a=4,c=9$，谱条件数 $\kappa=9/4$。简单区间多项式的衰减比为 $(9-4)/(9+4)=5/13$，而 Chebyshev 比为
$$
\frac{\sqrt{9/4}-1}{\sqrt{9/4}+1}=\frac{3/2-1}{3/2+1}=\frac15.
$$
三步时简单多项式能量误差系数上界为 $(5/13)^3=125/2197$，Chebyshev 上界系数为 $2(1/5)^3=2/125$，后者更小。本例矩阵本身只有两个不同的特征值，实际共轭梯度精确算术至多两步即终止，故三步真实误差已经为零。这两个非零数只是从谱区间得到的一般上界。

</div>

<div data-mb-solution="ch130-ex04-answer" data-mb-for="ch130-ex04">

**130.4** 解。设 $Ar_0=\lambda r_0$，正定性给 $\lambda>0$。因为 $p_0=r_0$，
$$
\alpha_0=\frac{\|r_0\|^2}{r_0^{\mathsf T}Ar_0}
=\frac{\|r_0\|^2}{\lambda\|r_0\|^2}=\frac1\lambda.
$$
故 $r_1=r_0-\alpha_0Ar_0=r_0-r_0=0$，过程终止。相应的解是 $x_1=x_0+r_0/\lambda$，它满足 $Ax_1=Ax_0+r_0=b$。初始误差沿单个特征方向，步长正好为这一方向上的伸缩因子之倒数，因此可在一步消除全部误差。

</div>

<div data-mb-solution="ch130-ex05-answer" data-mb-for="ch130-ex05">

**130.5** 解。前章得到一步 GMRES 近似 $x_G=(3/5,3/5)^{\mathsf T}$，残差 $r_G=(-1/5,2/5)^{\mathsf T}$，其平方范数为 $1/5$。一步共轭梯度近似 $x_C=(2/3,2/3)^{\mathsf T}$，残差 $r_C=(-1/3,1/3)^{\mathsf T}$，平方范数为 $2/9>1/5$。真实解 $x_*=(1/2,1)^{\mathsf T}$，能量误差平方分别为
$$
\|x_*-x_G\|_A^2=2(1/10)^2+(2/5)^2=9/50,
\quad
\|x_*-x_C\|_A^2=2(1/6)^2+(1/3)^2=1/6.
$$
$1/6<9/50$，所以共轭梯度确实具有更低能量误差，而 GMRES 具有更低欧氏残差。这两种最优解虽然处于同一候选直线，却优化不同的目标函数，因此一般不相同。

</div>

## 第一百三十一章

<div data-mb-solution="ch131-ex01-answer" data-mb-for="ch131-ex01">

**131.1** 解。第一次 Jacobi 使用旧向量零，故新坐标为 $(1/4,2/3)^{\mathsf T}$。Gauss–Seidel 首先同样计算第一坐标为 $1/4$；计算第二坐标时，立即代入新第一坐标，从而
$$
(x_1)_2=(2-1/4)/3=7/12.
$$
所以 Gauss–Seidel 得 $(1/4,7/12)^{\mathsf T}$，第二坐标比 Jacobi 的 $2/3=8/12$ 少 $1/12$。区别来自同一轮的更新顺序，而两者仍是在解同一线性方程组。该矩阵实对称正定且严格对角占优，两种迭代均有收敛保证。

</div>

<div data-mb-solution="ch131-ex02-answer" data-mb-for="ch131-ex02">

**131.2** 解。分解 $D=\operatorname{diag}(4,3)$，$L=\begin{pmatrix}0&0\\1&0\end{pmatrix}$，$U=\begin{pmatrix}0&1\\0&0\end{pmatrix}$。所以
$$
B_J=\begin{pmatrix}0&-1/4\\-1/3&0\end{pmatrix},\qquad
B_G=-(D+L)^{-1}U=\begin{pmatrix}0&-1/4\\0&1/12\end{pmatrix}.
$$
Jacobi 矩阵的特征多项式为 $t^2-1/12$，特征值为 $\pm1/\sqrt{12}$，故谱半径 $1/\sqrt{12}<1$。Gauss–Seidel 矩阵是上三角的，特征值为零和 $1/12$，故谱半径 $1/12<1$。由定理 131.1 两者都从任意初值收敛，但此例中后者的谱半径更小。

</div>

<div data-mb-solution="ch131-ex03-answer" data-mb-for="ch131-ex03">

**131.3** 解。三行的对角绝对值分别为三、四、二，非对角绝对值之和分别为一、二、一，逐行都严格小于对应对角绝对值。因此矩阵可逆且严格对角占优。由
$$
\|B_J\|_\infty=\max\{1/3,2/4,1/2\}=1/2
$$
得 $\|e_k\|_\infty\le 2^{-k}\|e_0\|_\infty$。同时命题 131.3 直接保证 Gauss–Seidel 的谱半径严格小于一，故也从任意初值收敛。本题的矩阵并非对称矩阵，所以这里应用的是严格行对角占优的充分条件，而不是正定性论证。

</div>

<div data-mb-solution="ch131-ex04-answer" data-mb-for="ch131-ex04">

**131.4** 解。令 $v=(1,1,1)^{\mathsf T}$，原矩阵可写为 $A=I_3/4+3vv^{\mathsf T}/4$。因为 $v^{\mathsf T}v=3$，在 $v$ 方向上特征值为 $1/4+9/4=5/2$，在 $v^\perp$ 上特征值为 $1/4$，重数二。因此正定。由于 $D=I_3$，Jacobi 迭代矩阵为 $B_J=I_3-A$，在 $v$ 方向特征值为 $-3/2$，在正交补上特征值为 $3/4$。取初始误差 $e_0=v$，则 $e_k=(-3/2)^kv$，长度不断增长，故发散。这证明正定性并不足以确保普通 Jacobi 的收敛。

</div>

<div data-mb-solution="ch131-ex05-answer" data-mb-for="ch131-ex05">

**131.5** 解。真实解是零。初始向量为 $(1,1)^{\mathsf T}$，其能量范数平方为 $x_0^{\mathsf T}Ax_0=6$。固定第二坐标为一，第一坐标的最小点为 $-1/2$，新向量 $(-1/2,1)^{\mathsf T}$ 的能量平方为 $3/2$，下降 $9/2$，恰等于 $a_{11}(-3/2)^2$。随后固定第一坐标 $-1/2$，第二坐标最小点为 $1/4$，故轮末向量为 $(-1/2,1/4)^{\mathsf T}$，其能量平方为 $3/8$，第二次下降 $9/8=2(-3/4)^2$。全轮从六下降到 $3/8$，验证坐标能量下降式。

</div>

## 第一百三十二章

<div data-mb-solution="ch132-ex01-answer" data-mb-for="ch132-ex01">

**132.1** 解。$D=2I_2$，故
$$
C=D^{-1/2}AD^{-1/2}=\tfrac12A
=\begin{pmatrix}1&1/2\\1/2&1\end{pmatrix}.
$$
它的特征值为 $a=1/2,c=3/2$。由定理 132.1，收敛参数范围为 $0<\omega<2/(3/2)=4/3$，而最佳固定参数为 $\omega_*=2/(a+c)=1$，精确最小收缩率 $q_*=(c-a)/(c+a)=1/2$。所以本例中的普通 Jacobi 恰好是最优固定加权 Jacobi，$D$ 范数误差每轮至多减为原来的一半。

</div>

<div data-mb-solution="ch132-ex02-answer" data-mb-for="ch132-ex02">

**132.2** 解。该矩阵的对角元为一，所以 $D=I_3$、$C=A$。上一章已得到谱 $5/2,1/4,1/4$。因此 $a=1/4,c=5/2$，允许区间为 $0<\omega<4/5$。最优参数为
$$
\omega_*=\frac2{1/4+5/2}=\frac8{11},\qquad
q_*=\frac{5/2-1/4}{5/2+1/4}=\frac9{11}.
$$
普通 Jacobi 使用 $\omega=1$，已经大于收敛区间的右端 $4/5$；对应较大的归一化特征值 $5/2$ 的误差倍率为 $1-5/2=-3/2$，故对相应特征方向发散。适当欠松弛后才具备统一收敛保证。

</div>

<div data-mb-solution="ch132-ex03-answer" data-mb-for="ch132-ex03">

**132.3** 解。第一坐标当前残差为 $r_1=-3$，更新量为 $(3/2)(-3)/2=-9/4$，所以更新后向量为 $(-5/4,1)^{\mathsf T}$，能量范数平方为
$$
2(25/16)+2(1)-2(5/4)=21/8.
$$
此时第二坐标残差为 $-(-5/4+2)=-3/4$，其更新量为 $(3/2)(-3/4)/2=-9/16$，轮末向量为 $(-5/4,7/16)^{\mathsf T}$。轮末能量平方为 $2(25/16)+2(49/256)-2(35/64)=309/128$。初始能量为六，第一坐标后为 $21/8$，第二坐标后为 $309/128$，确实逐步严格下降。

</div>

<div data-mb-solution="ch132-ex04-answer" data-mb-for="ch132-ex04">

**132.4** 解。此时 $D^{-1}A=I$，$L=U=0$，所以加权 Jacobi 的迭代矩阵为 $I-\omega I=(1-\omega)I$。顺序松弛的整轮矩阵 (132.6) 也为 $D^{-1}((1-\omega)D)=(1-\omega)I$。因此两者每步的误差均乘 $1-\omega$，收敛当且仅当 $|1-\omega|<1$，即 $0<\omega<2$。令 $\omega=1$，误差矩阵为零，任意初值一步即得到真实解 $D^{-1}b$。其他参数在原误差非零时都不能一步精确求解，和精确允许范围、最优参数结论一致。

</div>

<div data-mb-solution="ch132-ex05-answer" data-mb-for="ch132-ex05">

**132.5** 解。由 (132.8)，函数下降量为
$$
\frac{\omega(2-\omega)}{2\cdot4}\,2^2
=\tfrac12\omega(2-\omega).
$$
代入四个参数，$\omega=1/2$ 时为 $3/8$，$\omega=1$ 时为 $1/2$，$\omega=3/2$ 时为 $3/8$，$\omega=2$ 时为零。这个下降量是 $\frac12(1-(\omega-1)^2)$，在 $\omega=1$ 时达到唯一最大值，因为正好移动到该坐标上的二次函数最小点。$\omega=2$ 虽然更新量可能非零，却把该坐标带到关于最小点的对称位置，函数值不降，因此处在能量严格下降所需区间的边界。

</div>

## 第一百三十三章

<div data-mb-solution="ch133-ex01-answer" data-mb-for="ch133-ex01">

**133.1** 解。$M^{-1/2}=\operatorname{diag}(1/\sqrt2,1/\sqrt3)$，因此
$$
\widehat A=M^{-1/2}AM^{-1/2}=\operatorname{diag}(2,3).
$$
其特征值为二、三，谱条件数等于 $3/2$。原正定矩阵 $A$ 的特征值为四、九，原条件数为 $9/4>3/2$，所以本例预条件改善了条件数。对广义 Rayleigh 商而言，分子是 $4v_1^2+9v_2^2$，分母是 $2v_1^2+3v_2^2$，在两坐标方向分别取得二和三，也与变换后矩阵的两个谱端点一致。

</div>

<div data-mb-solution="ch133-ex02-answer" data-mb-for="ch133-ex02">

**133.2** 解。直接左乘得
$$
B=M^{-1}A=\begin{pmatrix}2&1\\1/2&1\end{pmatrix}.
$$
两个非对角元不同，故 $B$ 不是欧氏实对称矩阵。另一方面
$$
MB=\begin{pmatrix}1&0\\0&2\end{pmatrix}
\begin{pmatrix}2&1\\1/2&1\end{pmatrix}
=\begin{pmatrix}2&1\\1&2\end{pmatrix},
$$
而
$$
B^{\mathsf T}M=\begin{pmatrix}2&1/2\\1&1\end{pmatrix}
\begin{pmatrix}1&0\\0&2\end{pmatrix}
=\begin{pmatrix}2&1\\1&2\end{pmatrix}.
$$
所以它在 $M$ 内积下确实自伴。这个加权自伴性才是左乘预条件所保留的对称结构。

</div>

<div data-mb-solution="ch133-ex03-answer" data-mb-for="ch133-ex03">

**133.3** 解。$D=\operatorname{diag}(4,9)$，两个非对角元素经归一化后均为 $1/\sqrt{4\cdot9}=1/6$，所以 $\delta=1/6<1$。由命题 133.3，条件数至多为
$$
\frac{1+1/6}{1-1/6}=\frac75.
$$
新矩阵是 $\begin{pmatrix}1&1/6\\1/6&1\end{pmatrix}$，其对称和反对称方向的特征值分别为 $7/6,5/6$，真实条件数为 $(7/6)/(5/6)=7/5$，正好达到这个界。不是每个矩阵都达到该估计的等号，本例是由于两个极端特征值恰为由绝对行和估计得到的两个端点。

</div>

<div data-mb-solution="ch133-ex04-answer" data-mb-for="ch133-ex04">

**133.4** 解。由定理 133.2，$2I\preceq M^{-1/2}AM^{-1/2}\preceq5I$，所以谱位于 $[2,5]$，条件数至多 $5/2$。若改用预条件矩阵 $M'=dM$，其中 $d>0$，则 $(dM)^{-1/2}=d^{-1/2}M^{-1/2}$，新变换矩阵是
$$
(M')^{-1/2}A(M')^{-1/2}=\frac1dM^{-1/2}AM^{-1/2}.
$$
所有特征值同时乘 $1/d$，最大与最小特征值的比值不变。因此仅改变预条件的整体正尺度不能改变实际条件数；新的谱界相应变为 $[2/d,5/d]$，其给出的条件数上界仍为 $5/2$。

</div>

<div data-mb-solution="ch133-ex05-answer" data-mb-for="ch133-ex05">

**133.5** 解。原残差为 $r=b$，其欧氏范数平方是 $4+9=13$。变换后 $\widehat r=M^{-1/2}r=(\sqrt2,\sqrt3)^{\mathsf T}$，其范数平方为 $2+3=5=r^{\mathsf T}M^{-1}r$。原真实解为 $x_*=(1/2,1/3)^{\mathsf T}$，故能量误差平方为
$$
x_*^{\mathsf T}Ax_*=4(1/2)^2+9(1/3)^2=2.
$$
变换后的解为 $y_*=(\sqrt2/2,\sqrt3/3)^{\mathsf T}$，对应 $\widehat A=\operatorname{diag}(2,3)$。其能量误差平方是 $2(\sqrt2/2)^2+3(\sqrt3/3)^2=2$。所以两种欧氏残差不同，能量误差却相同，核对了 (133.5)。

</div>

## 第一百三十四章

<div data-mb-solution="ch134-ex01-answer" data-mb-for="ch134-ex01">

**134.1** 解。$r_0=b=(2,3)^{\mathsf T}$，解 $Mz_0=r_0$ 得 $z_0=(1,1)^{\mathsf T}$，故 $p_0=z_0$。分子 $r_0^{\mathsf T}z_0=5$，而 $p_0^{\mathsf T}Ap_0=4+9=13$，所以
$$
\alpha_0=5/13,\quad x_1=(5/13,5/13)^{\mathsf T},\quad
r_1=b-\alpha_0Ap_0=(6/13,-6/13)^{\mathsf T}.
$$
残差与初始搜索方向在欧氏内积中正交，因为 $r_1^{\mathsf T}p_0=0$；同时 $r_1^{\mathsf T}M^{-1}r_0=0$，验证 PCG 所要求的残差加权正交性。

</div>

<div data-mb-solution="ch134-ex02-answer" data-mb-for="ch134-ex02">

**134.2** 解。由上一题 $r_1=(6/13,-6/13)^{\mathsf T}$，因此 $z_1=(3/13,-2/13)^{\mathsf T}$，$r_1^{\mathsf T}z_1=30/169$。所以
$$
\beta_0=6/169,\qquad
p_1=\tfrac1{169}(45,-20)^{\mathsf T}.
$$
$A$ 共轭关系为 $p_0^{\mathsf T}Ap_1=(4\cdot45-9\cdot20)/169=0$。又有 $p_1^{\mathsf T}Ap_1=(4\cdot45^2+9\cdot20^2)/169^2=11700/28561$，于是
$$
\alpha_1=\tfrac{30/169}{11700/28561}=13/30.
$$
因此 $x_2=x_1+\alpha_1p_1=(5/13+3/26,\,5/13-2/39)^{\mathsf T}=(1/2,1/3)^{\mathsf T}$。直接代入 $A$ 得原右端 $(2,3)^{\mathsf T}$，第二步确为精确解。

</div>

<div data-mb-solution="ch134-ex03-answer" data-mb-for="ch134-ex03">

**134.3** 解。若初始残差为零，已完成。否则 $M=\gamma A$ 给出 $p_0=z_0=\gamma^{-1}A^{-1}r_0$。于是 $Ap_0=r_0/\gamma$，且
$$
p_0^{\mathsf T}Ap_0=\tfrac1\gamma p_0^{\mathsf T}r_0
=\tfrac1\gamma r_0^{\mathsf T}z_0.
$$
由 (134.1) 得 $\alpha_0=\gamma$，第一步残差 $r_1=r_0-\gamma Ap_0=0$，故精确求解。不过在计算 $z_0$ 时必须求解 $\gamma Az_0=r_0$，这与原矩阵方程的难度相同，已经需要求解原算子。因此这种理想谱预条件一般没有实际计算收益。

</div>

<div data-mb-solution="ch134-ex04-answer" data-mb-for="ch134-ex04">

**134.4** 解。谱等价界给 $a=1,c=4$，因此变换后的条件数不超过四。公式 (134.4) 中的衰减比为 $(\sqrt4-1)/(\sqrt4+1)=1/3$，四步能量误差满足
$$
\|x_*-x_4\|_A\le2(1/3)^4\|x_*-x_0\|_A
=\tfrac2{81}\|x_*-x_0\|_A.
$$
若在此前已经精确求解，此不等式同样成立。该推导依赖固定的实对称正定预条件矩阵 $M$、每步精确求解 $Mz_k=r_k$，以及算法按精确算术进行。若每步以不受控制的近似方式求解预条件方程或更换 $M$，不能直接援引同一个定理。

</div>

<div data-mb-solution="ch134-ex05-answer" data-mb-for="ch134-ex05">

**134.5** 解。将普通 CG 的搜索方向和步长记为 $p_k,\alpha_k$，新的 PCG 取 $M=dI$。初始时两种方法使用相同残差，PCG 的 $z'_0=r_0/d$，故 $p'_0=p_0/d$。若第 $k$ 步已有相同的近似解和残差，且 $p'_k=p_k/d$，则 PCG 步长为
$$
\alpha'_k=
\frac{r_k^{\mathsf T}(r_k/d)}{(p_k/d)^{\mathsf T}A(p_k/d)}
=d\alpha_k.
$$
所以对应更新量完全相同，下一近似解和残差也相同。PCG 的 $\beta'_k$ 是普通残差平方和比值的分子、分母同时除以 $d$，故等于普通 CG 的 $\beta_k$。新搜索方向 $p'_{k+1}=r_{k+1}/d+\beta_k p_k/d=p_{k+1}/d$。由归纳知近似解和残差序列完全相同，搜索方向缩放 $1/d$，步长缩放 $d$。

</div>

## 第一百三十五章

<div data-mb-solution="ch135-ex01-answer" data-mb-for="ch135-ex01">

**135.1** 解。由矩阵对角元素均为二、次对角元为一，
$$
p_0(t)=1,\quad p_1(t)=2-t,\quad
p_2(t)=(2-t)^2-1=(1-t)(3-t).
$$
一阶主子矩阵为 $(2)$，唯一特征值为二；二阶矩阵特征值为一、三。两级严格交错关系恰是 $1<2<3$，与定理 135.3 一致。两个多项式 $p_1,p_2$ 的根没有重合，直接对应不可约性条件；本例次对角元一非零，因此所有相关特征值都简单。

</div>

<div data-mb-solution="ch135-ex02-answer" data-mb-for="ch135-ex02">

**135.2** 解。所有对角元为零、次对角元为一，代入 (135.1) 得
$$
p_1(t)=-t,\quad p_2(t)=t^2-1,\quad
p_3(t)=(-t)(t^2-1)-(-t)=-t(t^2-2).
$$
一阶特征值唯一为零；二阶为 $-1,1$；三阶为 $-\sqrt2,0,\sqrt2$。对应交错关系为 $-1<0<1$ 以及 $-\sqrt2<-1<0<1<\sqrt2$。每个相邻主子矩阵的特征值都不相同，尽管一阶与三阶这些不相邻的主子矩阵都包含特征值零，这不违反严格交错定理。

</div>

<div data-mb-solution="ch135-ex03-answer" data-mb-for="ch135-ex03">

**135.3** 解。矩阵作用为 $T(v_1,v_2,v_3)^{\mathsf T}=(v_2,v_1+v_3,v_2)^{\mathsf T}$。当特征值为零时，方程要求 $v_2=0,\ v_3=-v_1$，可取 $(1,0,-1)^{\mathsf T}$。当特征值为 $\sqrt2$ 时，第一行给 $v_2=\sqrt2v_1$，第二行给 $v_3=\sqrt2 v_2-v_1=v_1$，第三行自然成立。因此可取 $(1,\sqrt2,1)^{\mathsf T}$。两个向量的第一、末坐标都非零。且每个对应特征值的全部坐标均由第一坐标唯一确定，故各特征空间恰一维。这也直接体现了不可约条件带来的坐标递推结构。

</div>

<div data-mb-solution="ch135-ex04-answer" data-mb-for="ch135-ex04">

**135.4** 解。若 $j=1$，$p_{j-1}=p_0=1\ne0$。若 $j\ge2$，由定理 135.2 的相邻多项式无共同零点性质，$p_{j-1}(t)\ne0$。接着利用三项递推，
$$
p_{j+1}(t)=(a_{j+1}-t)p_j(t)-b_j^2p_{j-1}(t)
=-b_j^2p_{j-1}(t).
$$
不可约性给 $b_j^2>0$，因此 $p_{j+1}(t)\ne0$，且其符号恰与 $p_{j-1}(t)$ 相反。这里必须有 $j<n$ 才能讨论下一个多项式；在最后一项为零时不再有同样的两邻项比较。

</div>

<div data-mb-solution="ch135-ex05-answer" data-mb-for="ch135-ex05">

**135.5** 解。因为第二个次对角元为零，矩阵分成两个相同的二阶块 $B=\begin{pmatrix}2&1\\1&2\end{pmatrix}$。每块特征多项式为 $(1-t)(3-t)$，因此四阶特征行列式为
$$
p_4(t)=((1-t)(3-t))^2=(1-t)^2(3-t)^2.
$$
整体特征值为一和三，重数各二。三阶主子矩阵由整个第一块和一个对角元二组成，谱为 $1,2,3$。例如 $\lambda_1^{(4)}=1=\lambda_1^{(3)}$，故交错不能严格。这不与一般非严格 Cauchy 交错冲突，失败的是不可约性带来的加强结论。

</div>

## 第一百三十六章

<div data-mb-solution="ch136-ex01-answer" data-mb-for="ch136-ex01">

**136.1** 解。多项式序列为 $p_0=1,p_1=2-t,p_2=(2-t)^2-1$。
当 $t=0$ 时数值为 $1,2,3$，符号全正，所以 $V=0$，且 $p_2\ne0$，得 $N_<(0)=N_{\le}(0)=0$。
当 $t=2$ 时数值为 $1,0,-1$，删去内部零项后是正、负，变化一次，$p_2\ne0$，故两计数均为一。
当 $t=3$ 时代入得 $1,-1,0$，删除末零后变化一次，但 $p_2=0$，所以 $N_<(3)=1,N_{\le}(3)=2$。真实特征值为一、三，与三个数值位置的计数完全吻合。

</div>

<div data-mb-solution="ch136-ex02-answer" data-mb-for="ch136-ex02">

**136.2** 解。序列为 $p_0=1,p_1=-t,p_2=t^2-1,p_3=-t(t^2-2)$。当 $t=0$ 时得到 $1,0,-1,0$，删去零项后为正、负，变化一次。末项为零，故 $N_<(0)=1,N_{\le}(0)=2$。当 $t=1$ 时得到 $1,-1,0,1$，删去零项后正、负、正，变化两次。末项非零，故严格与非严格计数均为二。这些计数分别符合真实谱 $-\sqrt2,0,\sqrt2$。内部零项的两个邻项符号相反，删除它仍恰保留一处变化；末项为零另外影响是否计入恰等于该数的特征值，所以必须分别处理。

</div>

<div data-mb-solution="ch136-ex03-answer" data-mb-for="ch136-ex03">

**136.3** 解。该矩阵是两个相同不可约二阶矩阵 $\begin{pmatrix}2&1\\1&2\end{pmatrix}$ 的直和。对一个块，$p_0=1,p_1=2-t,p_2=(2-t)^2-1$。在 $t=1$ 时序列为 $1,1,0$，严格计数零、非严格计数一；在 $t=2$ 时序列为 $1,0,-1$，两个计数均一；在 $t=3$ 时序列为 $1,-1,0$，严格计数一、非严格计数二。两块相加，整体得到
$$
(N_<,N_{\le})(1)=(0,2),\quad
(N_<,N_{\le})(2)=(2,2),\quad
(N_<,N_{\le})(3)=(2,4).
$$
故一和三分别具有重数二，块级计算恰好将同一数值的两个来源都计入。

</div>

<div data-mb-solution="ch136-ex04-answer" data-mb-for="ch136-ex04">

**136.4** 解。目标序号 $j=3$。第一次中点为 $t=0$，由习题 136.2 得 $N_{\le}(0)=2<3$，所以新区间为 $(0,3)$。第二次中点为 $t=3/2$，代入多项式得到 $1,-3/2,5/4,-3/8$，符号正负正负，变化三次，且末项非零。因此 $N_<(3/2)=3\ge3$，新区间为 $(0,3/2)$。第三次取 $t=3/4$，序列为 $1,-3/4,-7/16,69/64$，符号正负负正，变化二次，末项非零，所以 $N_{\le}(3/4)=2<3$，新区间为 $(3/4,3/2)$。其长度为 $6/8=3/4$，且目标真实值 $\sqrt2$ 正位于这个区间内。

</div>

<div data-mb-solution="ch136-ex05-answer" data-mb-for="ch136-ex05">

**136.5** 解。初始长度 $7-(-5)=12$，目标区间长度至多 $1/100$，要求 $12/2^k\le1/100$，即 $2^k\ge1200$。因 $2^{10}=1024<1200<2048=2^{11}$，故十一轮足以保证达到所需长度，除非已经提前命中目标。若中点 $t$ 恰为某个有重数的特征值，必须计算严格计数 $N_<(t)$ 和非严格计数 $N_{\le}(t)$。目标序号 $j$ 满足 $N_<(t)<j\le N_{\le}(t)$ 时，已经精确命中 $\lambda_j=t$；否则按 $j$ 在该段序号左侧还是右侧选择相应半区间，而不是见到零行列式就无条件停止。

</div>

## 第一百三十七章

<div data-mb-solution="ch137-ex01-answer" data-mb-for="ch137-ex01">

**137.1** 解。$\|x\|=5$，取 $v=x-5e_1=(-2,4)^{\mathsf T}$。其长度平方为 $20$，所以
$$
H=I_2-\tfrac2{20}
\begin{pmatrix}4&-8\\-8&16\end{pmatrix}
=\tfrac15\begin{pmatrix}3&4\\4&-3\end{pmatrix}.
$$
直接平方得
$$
H^2=\tfrac1{25}\begin{pmatrix}25&0\\0&25\end{pmatrix}=I_2.
$$
与原向量相乘得 $(9+16,12-12)^{\mathsf T}/5=(5,0)^{\mathsf T}$，满足所需消去条件。矩阵本身实对称，结合 $H^2=I$ 也验证了它的正交性。

</div>

<div data-mb-solution="ch137-ex02-answer" data-mb-for="ch137-ex02">

**137.2** 解。取 $Q=\operatorname{diag}(1,H)$，其中 $H$ 是上一题的正交反射。令 $w=(3,4)^{\mathsf T}$，则 $A$ 可分块写成 $\begin{pmatrix}2&w^{\mathsf T}\\w&5I_2\end{pmatrix}$。因为 $Hw=(5,0)^{\mathsf T}$ 且 $H^{\mathsf T}(5I_2)H=5I_2$，
$$
Q^{\mathsf T}AQ=
\begin{pmatrix}2&5&0\\5&5&0\\0&0&5\end{pmatrix}.
$$
该矩阵保持对称并具有三对角结构。它还恰有末尾零耦合，所以可立即分为一个二阶对角块和一个单点块。如果需要恢复其特征向量，只需对三对角矩阵中的向量左乘 $Q$ 即可。

</div>

<div data-mb-solution="ch137-ex03-answer" data-mb-for="ch137-ex03">

**137.3** 解。仍取 $Q=\operatorname{diag}(1,H)$。记原矩阵右上块为行向量 $(2,3)$，左下块为列向量 $(3,4)^{\mathsf T}$，右下块为 $I_2$。左下块经反射成为 $(5,0)^{\mathsf T}$，右上块变为
$$
(2,3)H=(18/5,-1/5).
$$
右下块保持 $I_2$。故
$$
Q^{\mathsf T}AQ=\begin{pmatrix}1&18/5&-1/5\\5&1&0\\0&0&1\end{pmatrix}.
$$
下方元素 $(3,1)$ 为零，所以是上 Hessenberg 矩阵；但位置 $(1,3)$ 的元素为 $-1/5\ne0$，因此不是三对角矩阵。原矩阵不对称，约化一般仅确保下方的 Hessenberg 结构，而没有对称性要求上方也满足相同结构。

</div>

<div data-mb-solution="ch137-ex04-answer" data-mb-for="ch137-ex04">

**137.4** 解。在处理第 $j$ 列之前，已处理的第 $i$ 列（$i<j$）满足所有行指标 $r>i+1$ 时 $A_{ri}=0$。对于 $r\ge j+1$，因为 $i\le j-1$，有 $r\ge j+1>i+1$，所以该列指定的末段全为零。本步的相似矩阵为 $Q_j=\operatorname{diag}(I_j,H_j)$。右乘 $Q_j$ 对前 $j$ 列保持不变，因此第 $i$ 列没有被右乘混合；左乘 $Q_j^{\mathsf T}$ 对该列的末段仅作 $H_j^{\mathsf T}$ 作用，零向量仍为零。因此这些已经得到的 Hessenberg 零元素不会被本步重新填充。

</div>

<div data-mb-solution="ch137-ex05-answer" data-mb-for="ch137-ex05">

**137.5** 解。因为 $Q$ 正交，$\|Qu\|_2=\|u\|_2=1$。且 $A Q=QB$，所以原坐标的 Rayleigh 商满足
$$
(Qu)^{\mathsf T}A(Qu)=u^{\mathsf T}Q^{\mathsf T}AQ u=u^{\mathsf T}Bu.
$$
近似特征对 $(\mu,u)$ 对应的原坐标向量为 $Qu$，其残差是
$$
AQu-\mu Qu=Q(Bu-\mu u).
$$
由于左乘 $Q$ 不改变长度，两者的残差范数完全相同。这说明在约化矩阵中求近似特征对之后，可以使用同一个残差证书检查变回原坐标后的结果。

</div>

## 第一百三十八章

<div data-mb-solution="ch138-ex01-answer" data-mb-for="ch138-ex01">

**138.1** 解。设 $H'=RQ+\mu I$。由分解关系，
$$
Q^{\mathsf T}HQ=Q^{\mathsf T}(QR+\mu I)Q=H',
$$
因此 $H'$ 与 $H$ 正交相似。利用迹循环性，
$$
\operatorname{tr}H'=\operatorname{tr}(HQQ^{\mathsf T})=\operatorname{tr}H.
$$
同时由行列式乘法和 $(\det Q)^2=1$ 得 $\det H'=\det(Q^{\mathsf T})\det(H)\det Q=\det H$。这里整个推导只需要 $Q$ 正交，不需要 $R$ 可逆，所以即使 $H-\mu I$ 奇异，迹与行列式依然保持。

</div>

<div data-mb-solution="ch138-ex02-answer" data-mb-for="ch138-ex02">

**138.2** 解。$\mu=1$ 时 $H-I=\begin{pmatrix}1&1\\1&1\end{pmatrix}$，取
$$
Q=\tfrac1{\sqrt2}\begin{pmatrix}1&-1\\1&1\end{pmatrix},\qquad
R=Q^{\mathsf T}(H-I)=\begin{pmatrix}\sqrt2&\sqrt2\\0&0\end{pmatrix}.
$$
矩阵 $Q$ 正交，$R$ 上三角，故为合法 QR 分解。相乘 $RQ=\operatorname{diag}(2,0)$，再加 $I$ 得 $H'=\operatorname{diag}(3,1)$。末尾的对角元恰为移位一，非对角元已全部消去。原矩阵不可约且一确为特征值，因而这直接核对了定理 138.3。

</div>

<div data-mb-solution="ch138-ex03-answer" data-mb-for="ch138-ex03">

**138.3** 解。$\mu=3$ 时 $H-3I=\begin{pmatrix}-1&1\\1&-1\end{pmatrix}$。取
$$
Q=\tfrac1{\sqrt2}\begin{pmatrix}-1&-1\\1&-1\end{pmatrix},
\qquad R=\begin{pmatrix}\sqrt2&-\sqrt2\\0&0\end{pmatrix}.
$$
容易验证 $QR=H-3I$，且 $Q$ 正交、$R$ 上三角。于是 $RQ=\operatorname{diag}(-2,0)$，加上 $3I$ 得 $H'=\operatorname{diag}(1,3)$。比较上一题可知，两种移位都保持谱集合 $\{1,3\}$，但末尾分离出的对角值分别等于自己的移位；精确消去并不意味着最终谱值必须按某个固定大小次序排列。

</div>

<div data-mb-solution="ch138-ex04-answer" data-mb-for="ch138-ex04">

**138.4** 解。将指定耦合置零后得到 $H_0=\begin{pmatrix}4&1&0\\1&2&0\\0&0&5\end{pmatrix}$，所以
$$
H-H_0=\tfrac1{1000}\begin{pmatrix}0&0&0\\0&0&1\\0&1&0\end{pmatrix}.
$$
此差矩阵的特征值为 $0,\pm1/1000$，因为在第二、第三坐标平面中恰交换两坐标后乘 $1/1000$。它实对称，故算子范数为 $1/1000$。由 Weyl 谱界，原矩阵与切分后矩阵的按非降顺序排列的每个对应特征值之差均不超过 $1/1000$。本例只是有明确谱误差界的近似切分，不应说所有特征值完全保持。

</div>

<div data-mb-solution="ch138-ex05-answer" data-mb-for="ch138-ex05">

**138.5** 解。若 $\mu\notin\operatorname{spec}H$，则 $H-\mu I$ 可逆。由 $H-\mu I=QR$ 且 $Q$ 正交可得 $R=Q^{\mathsf T}(H-\mu I)$ 也可逆；因为 $R$ 上三角，其所有对角元均非零，尤其末尾 $R_{nn}\ne0$。定理 138.3 正是通过 $\det(H-\mu I)=0$ 迫使末尾对角元为零，再由上三角结构和对称性得到完整的末尾零耦合。现有条件不成立，因此该论证不能保证一次移位后准确分离出一个等于 $\mu$ 的特征值；事实上如果末尾形成等于 $\mu$ 的单点块，就会与 $\mu$ 不是真实特征值矛盾。近似移位仍可用于迭代，但需另行检验之后的耦合大小。

</div>
