# 第六十七章　不同理想的迹对偶定义：导数怎样控制局部判别式

我们已经通过完整圆分域的整基判别式计算了绝对数域判别式，但任意子域未必有简单的整基。比直接求整基更稳定的是一个局部理想：它由迹配对所允许的分母定义，并具有很好用的塔式乘法律。这个理想通常称为不同理想（different），不要将它与底域中的判别式理想混为一谈。本章将从迹对偶本身构造不同理想，用 Lagrange 插值精确证明单生成整数环的不同理想由最小多项式导数生成，最后建立它与判别式和扩张塔之间的关系。

## 67.1 局部整数环和迹对偶

设 $K$ 是一个有限扩张 $\mathbb Q_p$（也可理解为数域在非零素理想处的完备化），$L/K$ 为有限扩张。记其离散赋值环为 $A=\mathcal O_K$ 与 $B=\mathcal O_L$，一致化元为 $\pi_K,\pi_L$，归一化赋值 $v_K,v_L$ 满足各自一致化元的赋值为一。这里使用局部域的基本整数环结构：$B$ 是有限自由 $A$-模（因为有限无挠模在离散赋值环上自由），其秩为 $[L:K]=N$；$B$ 为离散赋值环，且 $v_L$ 在 $K^\times$ 上等于 $e\,v_K$，其中 $e$ 为分歧指数。剩余次数记为 $f$，且 $N=ef$。这些也是前章数域素理想分解在指定素点完成化后给出的局部数据。

由于特征为零，$L/K$ 为可分扩张，域迹配对
$$
 (x,y)\longmapsto\operatorname{Tr}_{L/K}(xy)
$$
为非退化双线性配对。例如在代数闭包上，可分扩张经基域扩张后成为若干个分量的直积，配对变为各分量乘积求和的标准非退化形式，因此原配对也非退化。

**定义。** 迹对偶分式理想（也称余不同）为
$$
 C_{L/K}=\{x\in L:\operatorname{Tr}_{L/K}(xB)\subseteq A\},
 \qquad
 \mathfrak D_{L/K}=C_{L/K}^{-1}.
 \tag{67.1}
$$
为说明其确为分式理想，先取一个整数基 $b_1,\ldots,b_N$，令 $G$ 为迹矩阵 $G_{ij}=\operatorname{Tr}_{L/K}(b_ib_j)\in A$。非退化性说明 $G$ 在 $K$ 上可逆。相对于该基向量表示，$C_{L/K}$ 恰为 $G^{-1}A^N$，故它是一个全秩的 $A$-格，存在非零 $A$ 元素将其整体乘入 $B$。如果 $x\in C_{L/K}$、$b\in B$，则对任意 $y\in B$，因 $by\in B$，有 $\operatorname{Tr}(xby)\in A$，故 $xb\in C_{L/K}$。所以它还是 $B$-分式理想。

又 $B\subseteq C_{L/K}$，因为任意两个代数整数的乘积仍为代数整数，其迹属于底域整数环。由于 $B$ 为离散赋值环，其非零分式理想均为一致化元的整数次幂，故存在唯一整数 $d\ge0$ 使
$$
 C_{L/K}=\pi_L^{-d} B,\qquad
 \mathfrak D_{L/K}=\pi_L^d B.
 \tag{67.2}
$$
这个 $d$ 称为不同指数。它衡量迹配对在整数格上偏离完美性的程度：$d=0$ 时迹对偶格就是原整数环。

## 67.2 单生成整数环的导数公式

设 $B=A[\theta]$，其中 $\theta$ 是整数，$L=K(\theta)$。令 $P(T)\in A[T]$ 为 $\theta$ 的首一最小多项式，次数 $N$。这里 $P$ 的系数为整数（因 $\theta$ 整于 $A$ 且 $A$ 整闭），标准幂基 $1,\theta,\ldots,\theta^{N-1}$ 由单生成假设确为实际整数基。

**定理（单生成不同理想公式）。**
$$
 \boxed{C_{L/K}=\frac{1}{P'(\theta)}B,\qquad
       \mathfrak D_{L/K}=P'(\theta)B.}
 \tag{67.3}
$$

**证明。** 设 $\theta_1,\ldots,\theta_N$ 是 $P$ 在代数闭包中的不同根。对任意次数小于 $N$ 的 $K$ 系数多项式 $Q$，Lagrange 插值给出
$$
 Q(T)=\sum_{i=1}^N
 Q(\theta_i)\frac{P(T)}{(T-\theta_i)P'(\theta_i)} .
$$
两边次数均小于 $N$，且在每个 $\theta_i$ 处同值，因此相等。比较 $T^{N-1}$ 的系数（$P$ 首一，分式中的多项式首一且次数 $N-1$），得到
$$
 \sum_{i=1}^N\frac{Q(\theta_i)}{P'(\theta_i)}
   =[T^{N-1}]Q(T).
$$
左边正是 $\operatorname{Tr}_{L/K}(Q(\theta)/P'(\theta))$。对任意多项式 $R$，在模 $P$ 的标准余式上应用同一公式，得到
$$
 \operatorname{Tr}_{L/K}
       \left(\frac{R(\theta)}{P'(\theta)}\right)
 =[T^{N-1}](R\bmod P).
 \tag{67.4}
$$
由于 $P$ 为首一整数多项式，任何 $A[T]$ 中的 $R$ 除以 $P$ 后的余式仍属于 $A[T]$。因此 $\frac1{P'(\theta)}B$ 中每个元素同 $B$ 的乘积取迹都属于 $A$，得到它包含于 $C_{L/K}$。

反过来，为了验证这个包含是等号，考虑 $B$ 上的 $A$-值配对
$$
 \langle u,v\rangle=
 [T^{N-1}](U(T)V(T)\bmod P),
$$
其中 $U,V$ 分别为 $u,v$ 的标准幂基多项式代表。它在标准幂基上的矩阵 $M=(M_{ij})$（$0\le i,j<N$）具有下列结构：
$$
 M_{ij}=0\quad(i+j<N-1),\qquad
 M_{ij}=1\quad(i+j=N-1).
$$
其余项也在 $A$ 中，因为只涉及首一整数多项式取余。将列的顺序反转后，所得矩阵为三角矩阵且对角线全为一，所以 $\det M=\pm1$。因此该配对在整数格上完美：如果 $u\in L$ 满足 $\langle u,v\rangle\in A$ 对所有 $v\in B$，则其幂基坐标向量经 $M$ 变换为整数向量；逆矩阵有 $A$ 系数，从而 $u\in B$。

取任意 $x\in C_{L/K}$，令 $u=P'(\theta)x\in L$。由 (67.4)，对所有 $v\in B$，有 $\langle u,v\rangle=\operatorname{Tr}_{L/K}(xv)\in A$，所以上述完美性给出 $u\in B$，即 $x\in P'(\theta)^{-1}B$。因此两个分式理想相等，取逆得到不同理想公式。证毕。

此处强调 $B=A[\theta]$ 是不可省掉的前提。若 $\theta$ 只生成数域而没有生成全部整数环，则同样的插值论证只能给出 $A[\theta]$ 的迹对偶，而不能自动确定整个整数环的不同理想。

## 67.3 不同指数与判别式指数

记局部相对判别式理想为
$$
 \mathfrak d_{L/K}=(\det G)A,
$$
其中 $G$ 是任一 $A$-整数基的迹矩阵。若更换整数基，其变换矩阵行列式为 $A$ 的单位，故生成理想不变。

**定理。** 令 $d=v_L(\mathfrak D_{L/K})$ 为 (67.2) 中的不同指数，$f$ 为剩余次数，则
$$
 \boxed{v_K(\mathfrak d_{L/K})=f d.}
 \tag{67.5}
$$

**证明。** 上节已将迹对偶格表示为 $G^{-1}A^N$，原格为 $A^N$。因此 $C_{L/K}/B$ 同构于 $A^N/GA^N$（用乘以 $G$ 的映射）。对离散赋值环上的一个可逆矩阵，可使用整数行列初等变换化为对角形，每个对角元为单位乘以某个非负次幂 $\pi_K^{s_i}$（Smith 标准形）。这个结论可通过每次选最小赋值的非零元、用它整除同行列其他元并消去，随后对剩余子矩阵归纳得到。于是商模的有限长度为 $\sum_i s_i=v_K(\det G)$，因为每个 $A/(\pi_K^{s_i})$ 有恰 $s_i$ 层一维剩余域因子。

另一方面 $C_{L/K}/B=\pi_L^{-d}B/B$ 有恰 $d$ 层相邻一致化元幂商，而每一层同构于 $B/\pi_LB=k_L$。后者作为 $A$-模被 $\pi_K$ 消去，且在底层剩余域 $k_K$ 上维数为 $f$，故其 $A$-长度为 $f$。长度逐层相加，得到这个商模的长度等于 $fd$。比较两种计算即得 (67.5)。证毕。

这也说明为什么全分歧扩张中，局部判别式指数恰等于不同指数（$f=1$）；而一般扩张需额外乘上剩余次数。若一个局部扩张不分歧且迹对偶没有分母，两者都为零。

## 67.4 扩张塔中的不同乘法律

考虑完备局部域的塔 $K\subseteq M\subseteq L$，各整数环分别记为 $A,E,B$。

**定理。** 在 $L$ 中有
$$
 \boxed{\mathfrak D_{L/K}=
    \mathfrak D_{L/M}\,(\mathfrak D_{M/K}B).}
 \tag{67.6}
$$

**证明。** 对 $x\in L$，$x\in C_{L/K}$ 当且仅当 $\operatorname{Tr}_{L/K}(xb)\in A$ 对所有 $b\in B$。若此条件成立，对任意 $a\in E$，因 $ab\in B$，由迹的传递性可得
$$
 \operatorname{Tr}_{M/K}(a\,\operatorname{Tr}_{L/M}(xb))
 =\operatorname{Tr}_{L/K}(xab)\in A.
$$
这等价于 $\operatorname{Tr}_{L/M}(xb)\in C_{M/K}$ 对所有 $b\in B$。反过来后一个条件蕴含原条件（取 $a=1$），故二者等价。

由于 $E$ 为离散赋值环，其余不同是主分式理想，设 $C_{M/K}=uE$（某个 $u\in M^\times$）。于是
$$
 x\in C_{L/K}
 \ \Longleftrightarrow\
 \operatorname{Tr}_{L/M}((x/u)b)\in E
       \quad\text{对所有 }b\in B
 \ \Longleftrightarrow\
 x/u\in C_{L/M}.
$$
故 $C_{L/K}=uC_{L/M}=C_{L/M}(C_{M/K}B)$，对双方取逆分式理想便得到 (67.6)。证毕。

写不同指数分别为 $d_{L/K},d_{L/M},d_{M/K}$，因为 $M$ 一致化元在 $L$ 中的赋值为 $e(L/M)$，立即有
$$
 \boxed{d_{L/K}=d_{L/M}+e(L/M)\,d_{M/K}.}
 \tag{67.7}
$$
因此局部不同指数不是简单相加：较低层的不同理想扩张到较高层后，赋值归一化发生了比例变化。

例如 $L=\mathbb Q_p(\theta)$，$\theta$ 为 Eisenstein 多项式 $T^N-p$ 的根。由第五十五章的 Eisenstein 局部整基论证或下一章的统一全分歧整基引理，$B=\mathbb Z_p[\theta]$，$\theta$ 为一致化元，故
$$
 d_{L/\mathbb Q_p}=v_L(N\theta^{N-1})
   =N v_p(N)+(N-1).
$$
这里 $e=N,f=1$。若 $p\nmid N$，不同指数为 $N-1$；如果 $p\mid N$，原来导数系数 $N$ 还提供额外的不同指数 $Nv_p(N)$。下一章将把这一差异进一步解释为 Galois 自同构在各局部精度下的分歧。

## 习题

<div data-mb-exercise="ch67-ex01">

对 $P(T)=T^2-p$，$\theta^2=p$，在明确 $B=\mathbb Z_p[\theta]$ 的情况下，写出迹对偶格的生成式以及不同指数，并区分奇素数和 $p=2$。

</div>

<div data-mb-exercise="ch67-ex02">

设 $B=A[\theta]$ 且 $\theta$ 的最小多项式为 $P(T)=T^3+aT+b$，可分。写出对应于 (67.4) 的矩阵 $M$，核对它的行列式为正负一。

</div>

<div data-mb-exercise="ch67-ex03">

某局部扩张的剩余次数为三，不同指数为四。求判别式指数，并解释为什么不是四。

</div>

<div data-mb-exercise="ch67-ex04">

在局部塔 $K\subseteq M\subseteq L$ 中，设 $e(L/M)=3,d_{L/M}=2,d_{M/K}=5$。求 $d_{L/K}$；再说明其中 $e(L/M)$ 的系数来自哪一个赋值归一化关系。

</div>

<div data-mb-exercise="ch67-ex05">

令 $\theta$ 为 $T^5-5$ 在 $\mathbb Q_5$ 上的一个根，利用 Eisenstein 整基与导数公式计算不同指数和判别式指数。

</div>
