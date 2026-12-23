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
