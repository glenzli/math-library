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
