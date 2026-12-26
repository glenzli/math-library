# 第五百六十二章　零温传输的选解：最大熵最优面与对偶紧边支撑

熵正则化给有限运输问题带来唯一的正传输表，但当正则化强度趋于零时，原始线性费用可能有许多并列最优解。究竟迭代得到的平滑传输表会趋向其中哪一个？以前只证明了所有极限点都是线性最优，并没有确定选解。本章利用线性最优值的简单不等式，证明整个正则化解族在零温极限趋于最优面上的唯一最大熵矩阵。随后通过线性规划对偶的紧边条件识别原始最优面，并利用前章的活动支撑刻画最大熵解在哪些位置严格为正。这样便将极限选解、对偶价格和稀疏支撑三项分析联系起来。

## 562.1 最优面中的最大熵

设正概率边际 $\mu\in\mathbb R^m,\nu\in\mathbb R^n$，所有成本 $c_{ij}$ 有限，完整传输集合 $\Pi(\mu,\nu)$ 仍如第 557 章。记
$$
 W(P)=\sum_{ij}c_{ij}P_{ij},\quad
 W_{\min}=\min_{P\in\Pi}W(P),\quad
 \mathcal F=\{P\in\Pi:W(P)=W_{\min}\}.
$$
由于线性目标与紧非空凸可行域，$\mathcal F$ 是紧非空凸集，即原问题的最优面。

定义 Shannon 熵
$$
 H(P)=-\sum_{ij}P_{ij}\log P_{ij}.
$$
它连续且严格凹，因此在 $\mathcal F$ 上存在唯一最大点 $P^{\mathrm H}$。对任意 $\varepsilon>0$，记熵正则化传输的唯一最小点 $P_\varepsilon$，即最小化 $W(P)-\varepsilon H(P)$ 的点（与式（557.1）只相差常数）。$P_\varepsilon$ 为严格正矩阵；当 $\varepsilon$ 趋零时，最优点可能进入原传输域的边界，因此不能直接由正性推测极限支撑。

## 562.2 零温收敛的精确选解

**定理 562.1（零温极限取最大熵最优点）**　当 $\varepsilon\downarrow0$，
$$
 P_\varepsilon\longrightarrow P^{\mathrm H}.
 \tag{562.1}
$$
此外每个 $\varepsilon>0$ 均满足
$$
 H(P_\varepsilon)\ge H(P^{\mathrm H}),\qquad
 0\le W(P_\varepsilon)-W_{\min}
 \le\varepsilon[H(P_\varepsilon)-H(P^{\mathrm H})].
 \tag{562.2}
$$

**证明**　将 $P^{\mathrm H}$ 作为正则化目标的可行比较点，得到
$$
 W(P_\varepsilon)-\varepsilon H(P_\varepsilon)
 \le W_{\min}-\varepsilon H(P^{\mathrm H}).
$$
移项并结合原问题最优性 $W(P_\varepsilon)\ge W_{\min}$，就得式（562.2）。由于熵总在 $[0,\log(mn)]$ 范围内，知原费用趋于 $W_{\min}$。取任意趋零的 $\varepsilon_k$，并取对应矩阵的任意收敛子序列（由紧性存在），其极限 $P^0$ 原费用恰为 $W_{\min}$，故 $P^0\in\mathcal F$。又由熵连续及式（562.2）知 $H(P^0)\ge H(P^{\mathrm H})$；最大熵最优点唯一，故 $P^0=P^{\mathrm H}$。这对任意趋零序列及其聚点都成立，所以完整解族收敛至 $P^{\mathrm H}$。证毕。

同一不等式还可证明两项随温度单调的性质。

**定理 562.2（温度与熵、成本的单调性）**　若 $0<\varepsilon_1<\varepsilon_2$，则 $H(P_{\varepsilon_1})\le H(P_{\varepsilon_2})$ 且 $W(P_{\varepsilon_1})\le W(P_{\varepsilon_2})$。

**证明**　记 $W_i=W(P_{\varepsilon_i})$、$H_i=H(P_{\varepsilon_i})$。两个正则化问题的最优性分别给
$$
 W_1-\varepsilon_1 H_1\le W_2-\varepsilon_1 H_2,
 \qquad
 W_2-\varepsilon_2 H_2\le W_1-\varepsilon_2 H_1.
$$
整理得
$$
 \varepsilon_1(H_2-H_1)\le W_2-W_1\le
 \varepsilon_2(H_2-H_1).
$$
因为 $\varepsilon_2>\varepsilon_1$，必须有 $H_2-H_1\ge0$，从而左端非负并给成本非减。证毕。

该单调性说明更强熵权重下原线性成本可能提高，同时传输更分散；但它没有给出误差对每个具体温度的精确数值，式（557.4）仍是一般有限维普适上界。

## 562.3 原线性传输的对偶紧边

对成本最小化的运输线性规划，给行约束引入实数势 $\alpha_i$，给列约束引入实数势 $\beta_j$，得到对偶
$$
 \max_{\alpha,\beta}
   \left(\sum_i\alpha_i\mu_i+\sum_j\beta_j\nu_j\right),
 \qquad \alpha_i+\beta_j\le c_{ij}\quad(\forall i,j).
 \tag{562.3}
$$
非负传输变量的每列在一个行等式与一个列等式中系数均为 1，故正是这项对偶不等式。原问题可行有界，对偶由有限成本表显然非空（例如取足够小常数），强对偶保证存在达到相同值 $W_{\min}$ 的对偶最优势。

固定一组对偶最优势，定义紧边集合
$$
 E_0=\{(i,j):\alpha_i+\beta_j=c_{ij}\}.
$$

**定理 562.3（最优面即紧边传输集合）**　对于任意一组对偶最优势，原线性问题的最优面 $\mathcal F$ 恰是所有支撑于 $E_0$ 的可行传输矩阵。

**证明**　任意可行 $P$ 满足
$$
 W(P)-W_{\min}
 =\sum_{ij}(c_{ij}-\alpha_i-\beta_j)P_{ij}.
$$
由于每个松弛与每个元素都非负，差为零当且仅当在所有严格松弛的位置 $P_{ij}=0$。这恰是支撑于 $E_0$，故结论成立。证毕。

注意紧边只是可能出现在最优传输中的候选位置。某个紧边也可能在所有支撑于 $E_0$ 的可行表中被迫为零。不同的对偶最优势可能给出不同的紧边集合，但其对应的可行运输面都是同一个 $\mathcal F$。

## 562.4 最大熵解的精确支撑与缩放

定义原最优面的活动支撑
$$
 E_\star^{\mathrm{opt}}=
 \{(i,j):\text{存在 }P\in\mathcal F,\ P_{ij}>0\}.
$$
由定理 562.3，它包含在任何对偶最优紧边集内，并且由紧边支撑图及给定边际的可行性确定。对于固定一组对偶最优势，定理 559.2 已给出哪些紧边被紧邻域集合强制为零的准确判据。

**定理 562.4（最大熵最优点的活动结构）**　最大熵最优点 $P^{\mathrm H}$ 在 $E_\star^{\mathrm{opt}}$ 的所有位置严格正，在其余位置为零；其非零部分是全 1 核限制到 $E_\star^{\mathrm{opt}}$ 后的唯一正对角缩放。

**证明**　对任一活动边取一个可使该边为正的最优传输表，所有这些表的平均仍属于凸最优面，并且在全部活动边正。其余边则按定义在最优面中恒零。于是，将最大化 $H$ 等价改写为在 $E_\star^{\mathrm{opt}}$ 支撑上传输表最小化 $D_{E_\star^{\mathrm{opt}}}(P\Vert K)$，其中 $K$ 在活动位置取 1、其他位置为零；因为 $D$ 恰等于 $-H$ 加不依赖于 $P$ 的常数（总质量固定）。该支撑严格可行，故由定理 560.1，唯一最优点在活动边均正且是正对角缩放。证毕。

因此可以在数学上先用线性运输算法找到对偶最优势，保留紧边，再由有权 Hall 判据去除强制零边；最后对剩余活动支撑上的全 1 核做矩阵缩放，得到原最优面中的最大熵点。这与直接将 $\varepsilon$ 逐渐减小后的正则化矩阵极限一致，但提供了结构上更直接的选解方法。

例如两人均匀边际，成本
$$
 C=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$
全零对偶势可行且目标值 0，原线性问题将全部质量放在两个对角位置也达到 0，所以全零势为最优，紧边是 $(1,1),(1,2),(2,2)$。然而上一章已见这一三角支撑在均匀边际下迫使 $(1,2)$ 为零。所以实际活动支撑只有两个对角位置，最大熵最优矩阵就是 $\operatorname{diag}(1/2,1/2)$。这里“边上对偶约束取等号”不等于“存在流量通过该边”。

## 562.5 习题

<div data-mb-exercise="ch562-ex01">

当全部运输成本都为同一常数 $c$ 时，找出最大熵线性最优传输表，以及所有 $\varepsilon>0$ 下的正则化解。

</div>

<div data-mb-exercise="ch562-ex02">

两侧边际均为 $(1/2,1/2)$，成本 $C=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$。求 $\varepsilon>0$ 的正则化传输表，并直接验证其零温极限。

</div>

<div data-mb-exercise="ch562-ex03">

两侧边际均为 $(1/2,1/2)$，成本 $C=\left(\begin{smallmatrix}0&0\\0&0\end{smallmatrix}\right)$。列出原线性最优面的一个参数表示，并求唯一最大熵最优点。

</div>

<div data-mb-exercise="ch562-ex04">

对第 562.4 节的非对称成本例子，给出一个原线性可行传输表并证明它是最优点的充要条件是其 $(2,1)$ 元素为零；据此求唯一最优表。

</div>

<div data-mb-exercise="ch562-ex05">

若两个不同温度 $\varepsilon_1<\varepsilon_2$ 的最优解拥有相同熵，证明它们也有相同成本并且实际为同一个传输矩阵。

</div>
