# 第十六章　忠实平坦换底为什么不会遮住正合性的缺口

用两张开图覆盖一个空间时，可以先把函数限制到两张图，再在重叠上比较两份表达。对环的扩张 $A\to B$，相应的重叠不再用开集交，而用 $B\otimes_A B$。怎么证明相容的扩张后元素真由扩张前的元素唯一给出？这里有一个办法：再加一份 $B$ 作标记，原来难看的交替和就有了一个显式收缩。

## 16.1　平坦把正合送过去，忠实把正合带回来

本章环均交换保幺，张量积都在指定基环上。称环同态 $A\to B$ **平坦**，若 $B\otimes_A-$ 保持模的短正合列；若它此外检测零模，即 $B\otimes_A N=0$ 蕴含 $N=0$，就称为**忠实平坦**。以下只用这个等价的标准定义，不需先用素谱刻画它。

**引理 16.1。** 对平坦的 $A\to B$ 与任意上链复形 $K^\bullet$，有
$$
H^n(B\otimes_A K^\bullet)\cong B\otimes_A H^n(K^\bullet).
\tag{16.1}
$$
若扩张忠实平坦，$K^\bullet$ 正合当且仅当扩张后的复形正合。

**证明。** 对给定 $n$，用 $Z^n$、$D^n$ 分别表示循环与边界。平坦性保持 $Z^n\hookrightarrow K^n\to D^{n+1}$ 的短正合列以及 $D^{n+1}\hookrightarrow K^{n+1}$，故扩张后的循环是 $B\otimes_A Z^n$；它也保持前一微分到其像的分解，故扩张后的边界是 $B\otimes_A D^n$。再对 $0\to D^n\to Z^n\to H^n(K^\bullet)\to0$ 张量，得 (16.1)。忠实性恰好把右边每个上同调模是否为零带回原来的基环。

例如设 $f,g\in A$ 生成单位理想，则 $B=A_f\times A_g$ 忠实平坦。两份局部化都平坦，并且有限积作为 $A$-模等于直和。若 $N_f,N_g$ 都为零，任一 $n\in N$ 同时被某个 $f^u$ 与某个 $g^v$ 消去。若其中一个指数为零，$n$ 已为零；否则因 $f,g$ 生成单位理想，展开等于一的 $(af+bg)^{u+v-1}$，可见 $f^u,g^v$ 仍生成单位理想。因此 $n=0$。对比 $A=\mathbb Z,B=\mathbb Q$，扩张平坦却消去了 $\mathbb Z/2$，故不忠实。

## 16.2　把比较限制写成插入单位元

令 $M$ 为 $A$-模。增广 Amitsur 复形从 $C^{-1}=M$ 开始，对 $q\ge0$ 取
$$
C^q=B^{\otimes_A(q+1)}\otimes_A M.
$$
增广 $m\mapsto1\otimes m$。从 $C^q$ 到 $C^{q+1}$，第 $i$ 个映射 $\delta_i$ 是在 $q+1$ 个 $B$ 因子之间的第 $i$ 个空位插入 $1$，空位编号从零到 $q+1$；令 $d^q=\sum_i(-1)^i\delta_i$。两次插入单位的最终位置不随操作先后改变，但交换先后会将一个编号偏移一位，故两项符号相反。于是 $d^{q+1}d^q=0$，也包括增广处。

具体地，从 $C^0$ 的比较得到
$$
b\otimes m\longmapsto 1\otimes b\otimes m-b\otimes1\otimes m.
\tag{16.2}
$$
这正是[第八章](08_cech_complexes_and_comparison.md)的两次限制之差的代数版本：在仿射概形语言中，重叠的坐标环是 $B\otimes_A B$，两个嵌入 $B\to B\otimes_A B$ 恰对应两个投影。

## 16.3　加一份标记后，直接写出收缩

**定理 16.2（忠实平坦时的 Amitsur 正合性）。** 若 $A\to B$ 忠实平坦，任意 $A$-模 $M$ 的增广 Amitsur 复形正合。特别地，$M$ 正是 (16.2) 的核，识别由 $m\mapsto1\otimes m$ 给出。

**证明。** 对整条复形从左张量一份 $B$。将新增的标记因子写成 $b_\ast$，它不参与微分插入。对次数 $q\ge0$ 定义一个降低次数的映射
$$
h^q(b_\ast\otimes b_0\otimes\cdots\otimes b_q\otimes m)
=b_\ast b_0\otimes b_1\otimes\cdots\otimes b_q\otimes m.
$$
这是张量良定义的，因为 $B$ 的乘法是 $A$-双线性的。对一般阶，$h^{q+1}\delta_0$ 先在普通因子的最前面插一，接着把这个一乘到标记里，故为恒等。对 $i>0$，$h^{q+1}\delta_i=\delta_{i-1}h^q$：先吸收第一份普通因子后，原插入位置左移一位。两个交替符号相反，所以
$$
h^{q+1}d^q+d^{q-1}h^q=\operatorname{id}.
$$
在次数 $-1$ 同样有 $h^0d^{-1}(b_\ast\otimes m)=b_\ast\otimes m$。于是扩张后的增广复形可收缩，所有次数正合。再用引理 16.1 的忠实性，原复形也正合。这就把「多看一份可收缩」变成了「原来的匹配条件足够」。

为看清最低阶，可取对角扩张 $A\to A\times A$。此时 $C^0=M\times M$，$C^1$ 由有序对 $(i,j)\in\{0,1\}^2$ 各给一份 $M$。比较映射把 $(m_0,m_1)$ 送到 $(m_j-m_i)_{i,j}$，故核恰是对角的 $(m,m)$。在一般忠实平坦扩张里，(16.2) 的等化子承担的就是同一任务。它恢复的是已知 $M$ 的元素；至于一个给定的 $B$-模能不能连同其重叠信息一起下降为某个 $M$，则由[下一章](17_effective_descent_of_modules.md)回答。

对照资料：[The Stacks Project：Amitsur 增广复形的正合性](https://stacks.math.columbia.edu/tag/023M)。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 对 $A=\mathbb Z$、$B=\mathbb Q$、$M=\mathbb Z/2$，逐项计算增广 Amitsur 复形。说明哪里失去正合，又为何张量 $B$ 后看不见这个缺口。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 在对角扩张 $A\to A\times A$ 的复形中，把 $d^1$ 写成对三重指标 $(i,j,k)$ 的公式。直接验证每个一次循环都是零次余链的边界，不用定理 16.2。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 在忠实平坦扩张 $\mathbb R\to\mathbb C$ 中，利用
$$
\mathbb C\otimes_{\mathbb R}\mathbb C\longrightarrow\mathbb C\times\mathbb C,\quad
b\otimes c\longmapsto(bc,b\bar c)
$$
计算两个嵌入 $c\mapsto1\otimes c$ 与 $c\mapsto c\otimes1$ 的等化子。并验证显示的映射确为同构。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 对 $A=\mathbb Z$，证明 $B=\mathbb Z[1/2]\times\mathbb Z[1/3]$ 忠实平坦。再直接说明在两份局部化中选择的有理数，若在共同局部化中相同，则只能来自唯一整数。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 假设 $A\to B$ 有一个 $A$-线性收缩 $\ell:B\to A$，满足 $\ell(1)=1$，但不要求 $B$ 平坦。用 $\ell$ 直接构造原增广复形的收缩。给一个这样的 $B$ 并非平坦的例子。

</div>
