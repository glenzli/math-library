# 第八章　线性商怎样逐个给出 Betti 数

Taylor 分解把所有生成元的子集都放进复形，但其中有时会发生抵消。另一种办法是按次序每次添一个生成元，只问什么单项式乘它以后已经在旧理想里。如果这批乘数恰由若干变量生成，每步新增的部分就有一个简单的 Koszul 分解。本章说明何时这几步的 Betti 数可以直接相加，以及怎样保留每一项的多次数。

## 8.1　给旧理想添一个生成元

令 $S=k[x_1,\ldots,x_n]$，$\mathfrak m=(x_1,\ldots,x_n)$。设 $I\subsetneq S$ 为非零单项式理想，取其极小单项式生成元的一个次序 $m_1,\ldots,m_r$，写 $I_0=0$、$I_j=(m_1,\ldots,m_j)$。记 $\alpha_j$ 为 $m_j$ 的指数向量，$d_j=|\alpha_j|$ 为总次数。对一个多分次模 $M$，$M(-\alpha)$ 表示把每个齐次元的多次数提高 $\alpha$。

**命题 8.1（冒号理想与新增商）。** 令
$$
Q_j=(I_{j-1}:m_j)=\{s\in S:s m_j\in I_{j-1}\}.
$$
则
$$
Q_j=\left(\frac{m_h}{\gcd(m_h,m_j)}:h<j\right),\qquad
I_j/I_{j-1}\cong(S/Q_j)(-\alpha_j).
\tag{8.1}
$$
其中最大公因单项式的每个指数取两个对应指数的最小值。

**证明。** 先对一个单项式 $u$ 判断 $u m_j$ 是否属于 $I_{j-1}$。这等价于存在 $h<j$ 使 $m_h\mid u m_j$，按各变量的指数逐个比较，又等价于 $m_h/\gcd(m_h,m_j)\mid u$。单项式理想以它包含的单项式为 $k$-基，乘固定非零单项式也不会把两个不同项合并，所以逐项判断成立，给出第一式。再用 $s\mapsto sm_j+I_{j-1}$；它的核正是 $Q_j$，且由于 $I_j=I_{j-1}+Sm_j$ 而满射。乘 $m_j$ 使多次数增加 $\alpha_j$，所以得到第二式的保分次同构。当 $j=1$ 时，空生成集给出 $Q_1=0$。

**定义 8.2（线性商次序）。** 若对每个 $j$，都存在一批变量指标 $C_j\subseteq[n]$ 使 $Q_j=(x_i:i\in C_j)$，称给定的生成元次序具有**线性商**。零理想可以由空的变量集生成。这里的「线性」描述的是冒号理想，不是说 $m_j$ 自身为一次式。

## 8.2　由变量生成的商只带来一条次数斜线

对多分次 $S$ 模 $M$，依[第四章](04_multigraded_koszul_and_betti_numbers.md)使用
$$
\beta_{p,\alpha}(M)=\dim_k\operatorname{Tor}^S_p(k,M)_\alpha,\qquad
\beta_{p,q}(M)=\sum_{|\alpha|=q}\beta_{p,\alpha}(M).
$$
设 $\chi_F$ 为集合 $F\subseteq[n]$ 的指标向量。

**引理 8.3（变量商的自由分解）。** 设 $C\subseteq[n]$、$Q=(x_i:i\in C)$。对每个 $F\subseteq C$，$(S/Q)(-\alpha)$ 在同调次数 $|F|$、多次数 $\alpha+\chi_F$ 恰有一个 Betti 基元，除此以外没有别的 Betti 基元。

**证明。** 使用只含 $C$ 中变量的 Koszul 复形，生成元按 $F\subseteq C$ 标记，微分按第四章公式删去一个变量并乘上它。它是 $S/Q$ 的自由分解：在固定多次数中，只要有某个 $i\in C$ 的指数为正，第四章命题 4.2 的沿 $i$ 插入构造就给出该次数块的收缩；若所有 $C$ 中指数为零，则只有同调次数零的一项，恰对应 $S/Q$ 中该单项式。张量 $k=S/\mathfrak m$ 后，所有微分的系数 $x_i$ 都变成零。由第六章命题 6.3 所用的双复形比较，这一端的自由分解也计算 $\operatorname{Tor}^S_p(k,S/Q)$。最后按 $\alpha$ 移动次数，即得结论。

## 8.3　为什么新增的贡献不会彼此抵消

**定理 8.4（线性商的多分次 Betti 公式）。** 假设 $m_1,\ldots,m_r$ 给出线性商，且总次数满足 $d_1\le\cdots\le d_r$。则
$$
\beta_{p,\alpha}(I)
=\#\{(j,F):F\subseteq C_j,\ |F|=p,\ \alpha_j+\chi_F=\alpha\}.
\tag{8.2}
$$
特别地，$\beta_{p,q}(I)=\sum_{j:\,d_j+p=q}\binom{|C_j|}{p}$。

**证明。** 对 $j$ 归纳计算 $I_j$。由式 (8.1) 得短正合列
$$
0\longrightarrow I_{j-1}\longrightarrow I_j
\longrightarrow(S/Q_j)(-\alpha_j)\longrightarrow0.
$$
将之与分解 $k$ 的 Koszul 复形逐项张量，因各项自由，仍是复形的短正合列。取同调得到保持多次数的 Tor 长正合列。引理 8.3 说明右侧模的 $\operatorname{Tor}_p$ 只在总次数 $d_j+p$ 出现；归纳假设说明旧模的 $\operatorname{Tor}_{p-1}$ 只在不大于 $d_{j-1}+p-1\le d_j+p-1$ 的总次数出现。故从右侧的 $\operatorname{Tor}_p$ 到旧模的 $\operatorname{Tor}_{p-1}$ 的连结映射为零。$p=0$ 时连到零项；$j=1$ 时旧模为零，也不必比较次数。把 $p$ 换成 $p+1$ 同样得到进入旧模 $\operatorname{Tor}_p$ 的连结映射为零。

因此在固定同调次数和多次数上，有
$$
0\to\operatorname{Tor}^S_p(k,I_{j-1})
 \to\operatorname{Tor}^S_p(k,I_j)
 \to\operatorname{Tor}^S_p(k,(S/Q_j)(-\alpha_j))\to0
$$
的相应齐次块短正合列。维数可加，故这一层的贡献恰是引理 8.3 的指标子集；一直相加便得式 (8.2)。同一多次数若由不同的 $(j,F)$ 得到，每一份都要计入；这条公式并不为所得的同调空间选出唯一的基。

**例题 8.5（同一个多次数可以出现两次）。** 在 $S=k[x_1,x_2,x_3,x_4]$ 中，按 $x_1x_2,x_1x_3,x_2x_3,x_2x_4$ 的顺序生成 $I$。式 (8.1) 给出变量集依次为
$$
C_1=\varnothing,\qquad C_2=\{2\},\qquad C_3=\{1\},\qquad C_4=\{1,3\}.
$$
例如在最后一步，先前三项与 $x_2x_4$ 求商后的生成元是 $x_1,x_1x_3,x_3$，故只需 $x_1,x_3$。第 $2$ 项配 $\{2\}$ 与第 $3$ 项配 $\{1\}$ 都贡献多次数 $x_1x_2x_3$ 的一次 Betti 数；它们是两份，不是同一份的两种写法。按总次数合并，$I$ 的非零项是 $\beta_{0,2}=4$、$\beta_{1,3}=4$、$\beta_{2,4}=1$。

## 8.4　从理想的表回到商环的表

由 $0\to I\to S\to S/I\to0$ 的 Tor 长正合列，$S$ 自由给出 $\operatorname{Tor}_p^S(k,S/I)\cong\operatorname{Tor}_{p-1}^S(k,I)$，其中 $p\ge2$。对 $p=1$，同样成立，因为 $k\otimes_S I\to k\otimes_S S$ 由包含诱导，而 $I\subseteq\mathfrak m$ 使该映射为零。于是对 $p\ge1$ 有
$$
\beta_{p,\alpha}(S/I)=\beta_{p-1,\alpha}(I),
$$
另有 $\beta_{0,\mathbf0}(S/I)=1$。理想与商环表中的同调次数相差一位，不要把理想的一次关系直接填进商环的一次行。

当 $I$ 的极小生成元均为总次数 $d$，若 $\beta_{p,q}(I)$ 只在 $q=d+p$ 出现，称 $I$ 有 **$d$-线性分解**。在这里这确实等价于它的极小分解在第 $p$ 项只用总次数 $d+p$ 的生成元：从第六章 Taylor 分解截去商环得到 $I$ 的有限齐次自由分解；若某个微分矩阵有可逆的齐次系数，可用保次数基变换把它隔离成两个同次数生成元间的恒等箭头。相邻微分与它的复合为零，故这两个生成元和恒等箭头构成可删去的正合直和项。如此重复，自由秩每次下降，最后所有微分的项都在 $\mathfrak m$ 中；模 $\mathfrak m$ 后微分为零，所余基元即由 Betti 数给出。由定理 8.4，等次数生成且具有线性商的理想总有线性分解。

还有一个不用同调就能核对的总次数级数式。由式 (8.1) 的过滤和每一项的级数，若具有线性商便有
$$
H_{S/I}(t)=\frac{1-\sum_{j=1}^r t^{d_j}(1-t)^{|C_j|}}{(1-t)^n}.
\tag{8.3}
$$
因为 $H_{S/Q_j}(t)=1/(1-t)^{n-|C_j|}$，将这些新增商的级数相加得到 $H_I(t)$，再从 $H_S(t)$ 减去即可。式 (8.3) 本身不要求 $d_j$ 弱增；定理 8.4 则用这个条件辨认哪些逐层贡献能够在 Betti 表中直接保留。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 在 $k[x,y,z,w]$ 中取顺序 $xz,xw,yz,yw$。求每一步冒号理想、理想的全部非零多分次 Betti 数，以及 $S/I$ 中相应的同调次数。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 在 $k[x,y,z]$ 中令 $I=(x,y^2,yz^2)$，使用给定的生成元次序。列出全部非零 $\beta_{p,\alpha}(I)$ 并按总次数分组，指出为什么有线性商却没有一个统一的线性分解次数。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 比较同一理想 $I=(xy,yz,zw)$ 的两个次序 $xy,yz,zw$ 与 $xy,zw,yz$。指出哪个具有线性商，并用适当的次序算出全部非零的总次数 Betti 数。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 在 $k[x_1,x_2,x_3,x_4]$ 中令 $I=(x_1x_2,x_3x_4)$。说明任一生成元次序都不具有线性商，再直接写出生成元之间的关系，证明 $I$ 不具有 $2$-线性分解。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 对 $I=(x^2,xy,y^2)\subset k[x,y,z]$，用给定顺序的线性商求 $H_{S/I}(t)$ 与 $S/I$ 的总次数 Betti 数。再列出未被理想杀掉的单项式，独立核对级数。

</div>
