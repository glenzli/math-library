# 第二十八章　两份费米热态的占据谱相同，为什么仍能把它们区分开

只看某次测量的总粒子数，两份自由费米气体可能毫无区别：每个占据概率都对得上，连全部计数分布也相同。但占据对应的轨道如果换过，固定在实验室坐标里的局部测量就会看到差异。只将两列本征值逐项比较，正好会漏掉这部分。我们从有限 Fock 空间的密度矩阵出发，把这个问题化成一个单粒子矩阵公式。计算全程不要求两份态沿同一组轨道对角化，最后还会说明为什么「参考态规定某轨道必须空着」和「它只是很少占据」是两种不同的情况。

## 28.1　从单粒子占据矩阵到 Fock 密度矩阵

取有限维复 Hilbert 空间 $H$，令 $\mathcal F(H)=\bigoplus_{k=0}^{\dim H}\bigwedge^k H$。在某组正交基下以 $a_i^\dagger,a_j$ 表示产生和湮灭算子。矩阵 $Q$ 的约定是 $Q_{ji}=\operatorname{Tr}(\rho_Q a_i^\dagger a_j)$。$I$ 记相应空间上的单位，$\operatorname{tr}$ 表示单粒子迹，$\operatorname{Tr}$ 表示 Fock 迹，所有对数均取自然对数。

对 $0\le Q\le I$，在 $Q$ 的本征基中分别以概率 $p_i$ 占据轨道 $i$，且各占据独立，得到态 $\rho_Q$。这不是在任意指定基中假定占据独立。其数守恒正规序矩为相应二点相关矩阵的子行列式（第八章）：在该本征基中，不同占据集合的非匹配矩阵元为零，匹配者给占据概率的乘积；换基后两侧对轨道向量都交替多线性，得出一般形式。非数守恒矩为零，因 $\rho_Q$ 和总数算子可交换。正规序算子张成整个 Fock 算子代数：用真空投影 $\prod_i(I-a_i^\dagger a_i)$ 及其左右的产生、湮灭串可以得到任意占据基矩阵单位，再用反对易关系重排。因此这些矩唯一决定密度矩阵；特别地这一构造不依赖简并本征空间中所选的基。以下称之为**守粒子数的费米准自由态**，不讨论带非零配对二点函数的情形。

对单粒子算子 $A$ 定义二次量
$$
 d\Gamma(A)=\sum_{i,j}A_{ij}a_i^\dagger a_j,
 \qquad
 \operatorname{Tr}(\rho_Q d\Gamma(A))=\operatorname{tr}(QA).
 \tag{28.1}
$$
在本征基验证第二式也可以：对角项为 $A_{ii}p_i$，非对角项把占据图样变成另一个不同图样，迹为零。

若 $0<Q<I$，设 $g(Q)=\log Q-\log(I-Q)$。逐轨道计算得
$$
 \log\rho_Q=\big[\operatorname{tr}\log(I-Q)\big] I+d\Gamma(g(Q)).
 \tag{28.2}
$$
证明只需比较占据图样 $S$ 的对数权重：$\sum_i\log(1-p_i)+\sum_{i\in S}\log[p_i/(1-p_i)]$。右端随同一基变换作算子共轭，所以 (28.2) 是共同实验室坐标里的恒等式。另一种写法是 $\rho_Q=\det(I-Q)\,\Gamma_-(Q(I-Q)^{-1})$，其中 $\Gamma_-(X)=\bigoplus_k\bigwedge^k X$；真空扇区因子为 $1$，第 $k$ 扇区的因子是所占 $k$ 个本征值的乘积。这给出归一化，但 (28.2) 已足够处理两个不同本征基的问题。

## 28.2　两个不对易占据矩阵的相对熵

定义 $D(\rho\Vert\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)$；若 $\operatorname{supp}\rho$ 不包含于 $\operatorname{supp}\sigma$，定义为 $+\infty$。在迹里采用 $0\log0=0$。这个量有方向，通常不满足交换两个参数后的相等性。

**定理 28.1（降到单粒子空间）。** 若 $0\le Q\le I$、$0<R<I$，则
$$
 D(\rho_Q\Vert\rho_R)
 =\operatorname{tr}\left\{
  Q[\log Q-\log R]
 +(I-Q)[\log(I-Q)-\log(I-R)]
 \right\},
 \tag{28.3}
$$
其中端点的自对数项以连续延拓理解。令
$$
 \varphi(x)=x\log x+(1-x)\log(1-x),\qquad
 \Phi(Q)=\operatorname{tr}\varphi(Q),
$$
也可写成 $\Phi(Q)-\Phi(R)-\operatorname{tr}((Q-R)g(R))$。

**证明。** 先假设 $Q$ 也严格在区间内部。将 (28.2) 分别用于 $Q,R$，再用 (28.1)，得到
$$
 \operatorname{tr}\big[\log(I-Q)-\log(I-R)\big]
    +\operatorname{tr}Q\,[g(Q)-g(R)].
$$
整理为 (28.3)；这里没有将 $Q$ 与 $R$ 的函数交换。迹的这一运算也直接给出 $\Phi$ 的写法。若 $Q$ 有端点模，把同一组本征基里的 $p_i$ 连续移到区间内部。Fock 权重是这些 $p_i$ 的多项式，且 $x\log x$ 在零点有连续延拓；$\log\rho_R$ 固定有界，因此等式取极限仍成立。$\square$

等式还有一个解释不对易性的直接方法。令 $Q u_i=p_i u_i$、$R v_j=r_j v_j$，记 $w_{ij}=|\langle u_i,v_j\rangle|^2$，并令 $d(p\Vert r)=p\log(p/r)+(1-p)\log[(1-p)/(1-r)]$ 为两个伯努利分布的相对熵。展开迹得
$$
 D(\rho_Q\Vert\rho_R)=\sum_{i,j}w_{ij}\,d(p_i\Vert r_j).
 \tag{28.4}
$$
两基都正交完备，所以 $w$ 每行、每列和均为 $1$。这解释了为何光知道两个无标号的占据谱不够，还要知道轨道的重叠。由伯努利相对熵的非负性，$D=0$ 当且仅当所有 $w_{ij}>0$ 的位置都有 $p_i=r_j$。若这一条件成立，每个 $u_i$ 都落在 $R$ 的 $p_i$ 本征空间，故 $R=Q$；反向显然。公式 (28.3) 可与 [Dierckx、Fannes 与 Pogorzelska，命题 5](https://arxiv.org/abs/0709.1061) 对照。

**例 28.1（计数分辨不出的两份态）。** 取 $R=\operatorname{diag}(p,q)$，$0<p<q<1$，以二维实旋转 $U_\theta$ 得 $Q=U_\theta R U_\theta^*$，即在原坐标中把两条占据轨道共同转过 $\theta$。二者总数生成多项式都是 $(1-p+pz)(1-q+qz)$。但是在 (28.4) 中，非对角重叠权均为 $\sin^2\theta$，所以
$$
 D(\rho_Q\Vert\rho_R)
 =(q-p)[g(q)-g(p)]\sin^2\theta .
 \tag{28.5}
$$
相同的计数统计不意味着相同的矩阵，非对易性本身也不是相对熵为正的必要条件；不同的同时对角态同样可区分。

## 28.3　若参考态有必空和必满轨道

设 $E_0=\ker R$、$E_1=\ker(I-R)$、$H_*=(E_0\oplus E_1)^\perp$。Fock 空间中 $\rho_R$ 的支撑恰是 $E_0$ 空、$E_1$ 满而 $H_*$ 任意占据的子空间。则
$$
 D(\rho_Q\Vert\rho_R)<\infty
 \quad\Longleftrightarrow\quad
 Q|_{E_0}=0,\quad Q|_{E_1}=I|_{E_1}.
 \tag{28.6}
$$
必要性：对任一单位 $e\in E_0$，占据投影 $n_e$ 在参考支撑上为零，因此在 $\rho_Q$ 中期望也必须为零，即 $\langle e,Qe\rangle=0$。由 $Q\ge0$，这推出 $Qe=0$。对 $E_1$ 的 $e$ 用 $I-n_e$、$I-Q$ 得到 $Qe=e$。充分性：这些关系把 $Q$ 按两个确定性子空间和 $H_*$ 分块，按构造两份态的确定性因子相同，参考态在其余 Fock 空间上严格正。相对熵就是两份压缩到 $H_*$ 的态在 (28.3) 中的值；如果 $H_*=\{0\}$ 且条件满足，则为零。这里不存在把一个很小但非零的占据先圆成 $0$ 的自由。

## 28.4　相对熵怎样变成热平衡的差额

若单粒子无量纲能量为厄米矩阵 $K$，$R=(I+e^K)^{-1}$，有 $g(R)=-K$。对 $S(Q)=-\Phi(Q)$，(28.3) 于是化成
$$
 D(\rho_Q\Vert\rho_R)
 =\left[\operatorname{tr}(QK)-S(Q)\right]
   -\left[\operatorname{tr}(RK)-S(R)\right].
 \tag{28.7}
$$
取 $K=\beta(h-\mu I)$ 就得到自由费米气体的巨势差乘 $\beta$，其中 $h$ 是单粒子能量、$\mu$ 是化学势、$\beta>0$ 是逆温度（以 $k_B=1$）。它对 $Q$ 的变化严格非负，包括改变本征轨道而不动占据谱的变化。下一章从这一迹公式取二阶变化；不会假设扰动与参考矩阵共用本征基。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1　从外幂乘积读出配分函数。** 在 $0<Q<I$ 时证明 $\operatorname{Tr}\Gamma_-(X)=\det(I+X)$ 对 $X=Q(I-Q)^{-1}$ 成立，再将 $\operatorname{Tr}(\rho_Q z^N)$ 写成行列式。解释为什么这组数据保不住轨道方向。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2　两条相同的占据谱，轨道转过四十五度。** 取 $p=1/5,q=3/5,\theta=\pi/4$，具体求原第一轨道在两态的平均占据数和相对熵。用 (28.4) 判断这个特例中交换两态会不会改变数值。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3　一条必空、一条必满。** 取 $R=\operatorname{diag}(0,2/5,1)$。对 $Q=\operatorname{diag}(0,3/5,1)$ 求相对熵；再把 $Q$ 的前两个轨道旋转 $\theta$，$\sin\theta\ne0$，而保持参考态不动。计算第一轨道的平均占据，判断新的相对熵。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4　相对熵究竟哪一边在变。** 取严格内部的 $Q,R$，用单粒子迹形式求 $D(\rho_Q\Vert\rho_R)+D(\rho_R\Vert\rho_Q)$。在单轨道 $Q=(1),R=(1/2)$ 的边界例子分别求正反两向的值，检验相对熵不是距离。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5　给定二点矩，最大熵态是不是准自由的。** 设任意 Fock 密度矩阵 $\sigma$ 与 $0<Q<I$ 的 $\rho_Q$ 满足相同的所有 $\operatorname{Tr}(\sigma a_i^\dagger a_j)$。用 (28.2) 证明 $D(\sigma\Vert\rho_Q)=S(\rho_Q)-S(\sigma)$，并说明取等条件；允许 $\sigma$ 本身不守粒子数。

</div>

[查看习题解答](SOLUTIONS.md#第二十八章)
