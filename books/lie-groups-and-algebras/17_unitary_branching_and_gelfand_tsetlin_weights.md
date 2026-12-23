# 第十七章　一行谱指数怎样变成一张交错权表

把一个酉群表示限制到少一个坐标的子群时，它可能不再不可约。但各小表示并不会随便出现：每个新整数都被原表里两枚相邻整数夹住，而且每条允许的整行恰出现一次。本章从上一章已经证明的特征标出发，只做一组相邻列的相减，就把行列式拆成这些允许行的和。把这一操作逐层做下去，还可以给每条基线写出完整的环面权，而不仅是算出总共有多少条。

## 17.1　把最后一列特征坐标先取成一

设 $n\ge2$，固定弱递减整数列 $\lambda\in\mathbb Z^n$，写 $|\lambda|=\sum_i\lambda_i$。对长度 $n-1$ 的整数列 $\mu$，记 $\mu\prec\lambda$ 表示下面的交错条件：
$$
\lambda_i\ge\mu_i\ge\lambda_{i+1}\qquad(1\le i<n).
\tag{17.1}
$$
这自动推出 $\mu$ 弱递减，因为 $\mu_i\ge\lambda_{i+1}\ge\mu_{i+1}$。整行不是取不同下界的任意排序；每个位置有自己的闭区间，且端点可以相等。

**引理 17.1（交替商的单坐标展开）。** 对非零复坐标 $z_1,\ldots,z_{n-1},t$，有 Laurent 多项式恒等式
$$
s_\lambda(z_1,\ldots,z_{n-1},t)
=\sum_{\mu\prec\lambda} t^{|\lambda|-|\mu|}s_\mu(z_1,\ldots,z_{n-1}).
\tag{17.2}
$$

**证明。** 取 $a_i=\lambda_i+n-i$，它严格递减。把第十六章的交替行列式整体转置，令列对应指数 $a_i$，行对应坐标。先将各坐标除以 $t$，同时在第 $i$ 列提取 $t^{a_i}$。令 $y_j=z_j/t$，则分子取形为
$$
t^{\sum_i a_i}\,
\det\begin{pmatrix}
y_1^{a_1}&y_1^{a_2}&\cdots&y_1^{a_n}\\
\vdots&\vdots&&\vdots\\
y_{n-1}^{a_1}&y_{n-1}^{a_2}&\cdots&y_{n-1}^{a_n}\\
1&1&\cdots&1
\end{pmatrix}.
$$
从左到右执行第 $i$ 列减第 $i+1$ 列（$1\le i<n$）；这样右邻列尚未改变。末行变成前 $n-1$ 项为零，最后一项仍是 $1$。按末行展开后，第 $j$ 行第 $i$ 项可写成
$$
y_j^{a_i}-y_j^{a_{i+1}}
=(y_j-1)\sum_{b=a_{i+1}}^{a_i-1}y_j^b .
$$
这个等式也允许负指数，因为只用有限望远镜和，且 $y_j\ne0$。逐行提出 $y_j-1$，再按列把每个和展开，得到
$$
D_{\lambda+\delta^{(n)}}(z,t)
=\prod_{j<n}(z_j-t)
\sum_{\substack{a_{i+1}\le b_i\le a_i-1\\1\le i<n}}
 t^{\sum_i a_i-\sum_i b_i-(n-1)}D_{\mathbf b}(z).
$$
其中 $\mathbf b=(b_1,\ldots,b_{n-1})$ 严格递减：$b_i\ge a_{i+1}>b_{i+1}$。令 $\mu_i=b_i-(n-1-i)$，约束恰是 (17.1)，而指数 $\sum_i a_i-\sum_i b_i-(n-1)$ 正好化成 $|\lambda|-|\mu|$。分母满足
$$
D_{\delta^{(n)}}(z,t)
=D_{\delta^{(n-1)}}(z)\prod_{j<n}(z_j-t).
$$
在这些因子均非零处约掉，得到 (17.2)。因两侧都是 Laurent 多项式，等式延拓到相同特征值处，尤其允许把 $t$ 取成 $1$。

## 17.2　从同一个等式读出真正的分支

**定理 17.2（酉群限制的无重分解）。** 令 $\mathrm U(n-1)\times\mathrm U(1)$ 通过 $(A,t)\mapsto\operatorname{diag}(A,t)$ 嵌入 $\mathrm U(n)$，记 $\mathbb C_q$ 为圆周字符 $t\mapsto t^q$。有
$$
V_\lambda\big|_{\mathrm U(n-1)\times\mathrm U(1)}
\cong\bigoplus_{\mu\prec\lambda}V_\mu\boxtimes\mathbb C_{|\lambda|-|\mu|}.
\tag{17.3}
$$
只对 $\mathrm U(n-1)$ 限制时，同一批 $V_\mu$ 各出现一次。

**证明。** 由于右端圆周与 $\mathrm U(n-1)$ 交换，可先对圆周分权；每个权空间在 $\mathrm U(n-1)$ 下不变，再用紧群平均分解成不可约。因此任一项形如 $V_\mu\boxtimes\mathbb C_q$。在环面上它的特征标是 $s_\mu(z)t^q$，这些函数线性独立：先按圆周频率 $q$ 分开，随后用第十六章的不可约特征标正交性区分 $\mu$。由 (17.2) 等式的每项系数就是实际重数，并给出该项的圆周权。取 $t=1$ 时每个 $\mu$ 只有一个指数可来自右式，故忘掉圆周仍然无重。这是酉群的分支规则；可对读 [Paul D. Nelson 的表示论讲义，Gelfand–Tsetlin 分支部分](https://metaphor.ethz.ch/x/2019/fs/401-3226-01L/ex/notes-repn.pdf#page=38)。

例如 $n=3$、$\lambda=(2,1,0)$，允许的第二行是 $(2,1),(2,0),(1,1),(1,0)$。$\mathrm U(2)$ 上对应的维数是 $2,3,1,2$，其末坐标圆周权依次为 $0,1,1,2$。因此分支一共贡献 $8$ 维。另一方面，$\lambda+\delta^{(3)}=(4,2,0)$，Weyl 维数乘积为 $2\cdot(4/2)\cdot2=8$。注意两个不同的分量都有末坐标权 $1$；无重说的是对整个子群的不可约项，不是说一个圆周的各权只能出现一次。

## 17.3　沿子群链逐层分解，直到底的一条线

把 $\mathrm U(k)$ 都嵌在左上角，形成 $\mathrm U(1)\subset\mathrm U(2)\subset\cdots\subset\mathrm U(n)$。在每个上层分量中用定理 17.2，继续细分成下层的唯一同型分量。最后一层是 $\mathrm U(1)$，它的不可约都是一维。这样 $V_\lambda$ 得到一组线的正交直和，每条线由一张 **Gelfand–Tsetlin 交错表** 编号：
$$
\lambda^{(n)}=\lambda,\qquad
\lambda^{(k)}\in\mathbb Z^k,\qquad
\lambda^{(k-1)}\prec\lambda^{(k)}\quad(2\le k\le n).
$$
这里 $\lambda^{(k)}$ 表示第 $k$ 层整行，不是取 $\lambda$ 中第 $k$ 个坐标。不同的表可以有相同的底行，甚至相同的完整环面权，但仍标记不同的基线；在每条线取一个单位向量，就得到一组正交基，不需要额外选择混合相同环面权的线。

设 $h_k=|\lambda^{(k)}|$，$h_0=0$。沿第 $k$ 层的圆周因子，即仅改变对角线上第 $k$ 个位置的圆周，(17.3) 给的标量为 $z_k^{h_k-h_{k-1}}$。这个圆周和 $\mathrm U(k-1)$ 交换，在该层选中的整个分量上就是同一个标量，所以继续限制不会改变它的作用。乘上全部对角因子，一条线的权因此为
$$
z_1^{h_1}z_2^{h_2-h_1}\cdots z_n^{h_n-h_{n-1}}.
\tag{17.4}
$$
总次数为 $|\lambda|$，吻合中心字符；把所有表的权相加得到 $s_\lambda$，这为数权重数提供一种不必再次展开大行列式的方法。例如上一小节的八维例子中，权 $z_1z_2z_3$ 要求 $h_1=1,\ h_2=2$，可取第二行 $(2,0)$ 或 $(1,1)$，底行都为 $1$。它因此有两条基线，显示了无重限制与可能重复的环面权之间的差异。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 对 $\mathrm U(2)$ 的 $\lambda=(2,-1)$，列出限制到两个对角圆周时的全部权，并检查第二圆周的指数为何既可正也可负。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 对 $\mathrm U(3)$ 的 $\lambda=(3,1,1)$，给出限制到 $\mathrm U(2)\times\mathrm U(1)$ 的分解，并用各项维数和上章公式独立核对总维数。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 对 $\lambda=(3,1,0)$，先用分支规则计算交错表总数，再求权 $z_1 z_2^2 z_3$ 的重数。请给出所有实现该权的整行序列。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 证明行列式扭曲 $(\det)^q$ 将 (17.3) 中的各 $\mu$ 平移 $q$，并将末坐标圆周指数也加 $q$。用这一点或者直接用交错规则分解 $\mathrm U(3)$ 标准表示的对偶。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 判断 $V_\lambda$ 是否有非零的 $\mathrm U(n-1)$ 不变向量。若有，求不变子空间维数及末坐标圆周的权，再在 $n=3$ 时检验 $\lambda=(2,1,0)$ 和 $\lambda=(2,0,-1)$。

</div>
