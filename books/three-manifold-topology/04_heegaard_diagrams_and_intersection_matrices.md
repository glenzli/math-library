# 第四章　Heegaard 图的交叉矩阵与整系数同调

第二章把两块实心环面粘起来：真正留下的关系，是一侧子午线在另一侧经线方向上绕了几次。若两边各有好几个把手，每一条子午线都有一串这样的绕数。怎样从分割面上的曲线直接读出这些整数？又怎样分辨同样有十二个挠元素、但加法规律并不相同的两个同调群？

本章把属一的斜率计算改写成矩阵。两侧各有哪些圈能在内部填盘，是几何输入；整系数 Mayer–Vietoris 正合列则说明取哪个余核，哪些整数操作不会改变答案。

## 4.1 在把手体边界上分清能填盘的圈

属 $g$ 的**把手体**可以由一个三维球加 $g$ 个一把手得到。一把手写为 $D^2\times[-1,1]$，通过两端的圆盘附着到边界。把手体形变收缩到一张有 $g$ 个独立圈的图，因此其 $H_1(-;\mathbb Z)$ 为 $\mathbb Z^g$，高于一次的同调为零。它的边界是闭定向曲面 $\Sigma_g$。以 $D^2\times\{0\}$ 为第 $i$ 个把手的横盘，边界圈称为子午线 $\alpha_i$。沿把手走一次、再经原球边界回来的圈记为 $\lambda_i$。在标准边界连通和图中，可取成
$$
\alpha_i\cdot\alpha_j=\lambda_i\cdot\lambda_j=0,\qquad
\alpha_i\cdot\lambda_j=\delta_{ij},
\tag{4.1}
$$
其中 $\cdot$ 是定向曲面上的代数交叉数，交叉点取由曲面定向确定的正负号。只在同一把手选择相遇一次的两条曲线，再给它们配定向，就得到 (4.1)。

由于 $H_1(\Sigma_g;\mathbb Z)$ 是秩 $2g$ 的自由阿贝尔群，而这 $2g$ 个类的交叉配对矩阵是标准整可逆矩阵，它们是整数基。可以直接看到“整”从何来：对任意整数同调类，分别与各 $\alpha_i,\lambda_i$ 配对，给出整数系数。减去按这些系数拼成的基向量后，所得类与这 $2g$ 个类均配对为零；它们已张成有理同调，且配对在其基上非退化，所以剩余类本身为零。边界包含到把手体时，所有 $\alpha_i$ 都压成零同调类，而 $\lambda_i$ 分别映到图的 $g$ 个生成圈。因此它是满射，核正是子午线类张成的子群。

令 $H_L,H_R$ 是两块属 $g$ 的定向把手体。若用反转边界方向的微分同胚 $\varphi:\partial H_R\to\partial H_L$ 粘合，就给出闭定向三维流形 $M$ 的一个 **Heegaard 分解**。分割面的定向以下取自左侧，记为 $\Sigma=\partial H_L$；右侧的 $g$ 条子午线经 $\varphi$ 带到这同一张曲面上，记为 $\beta_1,\ldots,\beta_g$。一张给出两套子午线的分割面图称为 **Heegaard 图**。每套子午线均可通过一组互不相交的横盘把对应把手体切成球；这也区分了“随意画 $g$ 条闭曲线”和“给出一套能定义把手体的子午线”。

## 4.2 为什么一张交叉矩阵就能给出 $H_1$

记 $G=H_1(\Sigma;\mathbb Z)$，令 $L_\alpha,L_\beta\subseteq G$ 分别由两套子午线类张成。两边包含所诱导的一阶同调满射，分别是取商到 $G/L_\alpha$ 和 $G/L_\beta$。用领圈略微加厚两块，使交集收缩回 $\Sigma$，即可使用 Mayer–Vietoris。

**定理 4.1（分割面的同调记账）。** 对上述 Heegaard 分解，
$$
H_1(M;\mathbb Z)\cong G/(L_\alpha+L_\beta),\qquad
H_2(M;\mathbb Z)\cong L_\alpha\cap L_\beta .
\tag{4.2}
$$
令 $D$ 为 $g\times g$ 整数矩阵，$D_{ij}=\alpha_i\cdot\beta_j$。用两套子午线各自的基识别整数坐标后，上式分别给出
$$
H_1(M;\mathbb Z)\cong \operatorname{coker}D,\qquad
H_2(M;\mathbb Z)\cong \ker D.
\tag{4.3}
$$
此外 $H_0(M;\mathbb Z)=H_3(M;\mathbb Z)=\mathbb Z$，三次以上同调为零。

**证明。** Mayer–Vietoris 中，$\Sigma$ 和两块各自连通，所以 $H_0(\Sigma)\to H_0(H_L)\oplus H_0(H_R)$ 是 $1\mapsto(1,-1)$，单射。两块的 $H_2$ 都为零，故得到正合列
$$
0\longrightarrow H_2(M)\longrightarrow G
\xrightarrow{\ \Xi\ } G/L_\alpha\oplus G/L_\beta
\longrightarrow H_1(M)\longrightarrow0,
\quad
\Xi(v)=\bigl(v+L_\alpha,-v+L_\beta\bigr).
$$
这里约定系数均为整数。$\ker\Xi=L_\alpha\cap L_\beta$。其次，分别取代表并求和，定义
$$
(G/L_\alpha)\oplus(G/L_\beta)\longrightarrow G/(L_\alpha+L_\beta).
$$
它满射且杀掉 $\Xi(G)$。若 $a+b\in L_\alpha+L_\beta$，写 $a+b=u_\alpha+u_\beta$。令 $v=a-u_\alpha$，则 $a=v\bmod L_\alpha$ 且 $b=-v\bmod L_\beta$，所以在其核中的每一对都属于 $\Xi(G)$。这就证明 (4.2)。

现在按左侧的基展开 $\beta_j=\sum_i(A_{ij}\alpha_i+D_{ij}\lambda_i)$。从 (4.1) 可读出第二块系数确实是 $D_{ij}$；在模去 $L_\alpha$ 后，$\beta_j$ 就留下 $D$ 的第 $j$ 列。所以 $G/(L_\alpha+L_\beta)$ 是余核。把向量 $v\in\mathbb Z^g$ 识别为 $\sum_j v_j\beta_j\in L_\beta$，它同时属于 $L_\alpha$ 的充要条件为 $Dv=0$，给出核的描述。$H_0$ 由连通性得到；三次正合段中，两块的 $H_3,H_2$ 均为零，故 $H_3(M)\cong H_2(\Sigma)\cong\mathbb Z$；更高次从同一正合列得到零。

在属一分解中，若右侧子午线在左侧写成 $q\alpha_1+p\lambda_1$，矩阵就是 $(p)$。这恢复第二章的 $H_1$，也说明为什么子午线方向的 $q$ 不出现在这项同调中：那一部分在左边已经能填盘。它仍可影响实际粘合，不应当由同调计算将它从几何问题中删掉。

## 4.3 整数矩阵为什么不能只看秩

整矩阵可以在左右分别施加整数可逆基变换化为 Smith 形
$$
U D V=\operatorname{diag}(d_1,\ldots,d_r,0,\ldots,0),\qquad
0<d_1\mid d_2\mid\cdots\mid d_r .
$$
存在性的基本步骤是用行列交换、加整数倍和取反，配合 Euclid 除法，在左上角得到一个能整除所在子矩阵所有元素的正整数。若它还不能整除某个内部元素，先把该元素所在的行加到首行，再用余数把左上角的正数减小，故这个改进只能有限多次。随后消去首行首列，继续处理剩余子矩阵即可。基变换在整数上可逆，因此
$$
H_1(M;\mathbb Z)\cong
\mathbb Z^{g-r}\oplus\bigoplus_{i=1}^r\mathbb Z/d_i,\qquad
H_2(M;\mathbb Z)\cong\mathbb Z^{g-r}.
\tag{4.4}
$$
其中 $d_i=1$ 的项是零群。满秩时 $|\det D|$ 是挠群的元素个数，却不能读出全部循环因子。在 $2\times2$ 满秩的情形，首个因子 $d_1$ 是所有元素的最大公因数：整数行列操作不改变由元素生成的理想。第二个因子为 $|\det D|/d_1$，因为两种基变换的行列式都为 $\pm1$。

**例题 4.2（交叉矩阵并不唯一）。** 将 $M(2,1)$ 与 $M(6,1)$ 作连通和。可在两张分割面附近各选一只小球，每只球被分割面切成两个半球；挖掉后沿球面粘合并保持两侧配对，就把同侧把手体沿边界圆盘接成属二把手体。原来的子午线可以避开小球，所以新的交叉矩阵为 $\operatorname{diag}(2,6)$。若把右侧关系基换成“原来两列之和，原来的第一列”，矩阵改为
$$
\begin{pmatrix}2&2\\6&0\end{pmatrix}.
$$
它的行列式绝对值是 $12$，元素的最大公因数是 $2$，所以 Smith 因子仍为 $2,6$。这个流形的 $H_1$ 是 $\mathbb Z/2\oplus\mathbb Z/6$，$H_2$ 为零。这里只是给关系子群换了整数基，没有要求新基的每个列向量各自画成一条在图上不相交的子午线。

上面的连通和构造对任意两个 Heegaard 分解同样可做，因而合在一起的交叉矩阵为分块直和；它给出一个分解，但不保证其属数最小。另一方面，换定向、换基可能改掉若干交叉数，(4.2) 的两个子群却已经把所需的同调信息说清楚。矩阵不保存所有粘合信息：比如从一条右侧子午线穿过哪些左把手，原可写出一个自由群中的关系词，取同调只留下其中各生成元的指数和。忽略关系词的顺序后，不能从矩阵恢复三维流形或完整的基本群。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1。** 给一个属 $g$ 的 Heegaard 分解作连通和，连通和的另一项取第二章的 $M(1,0)$，并使用它的属一分解。写出新交叉矩阵，求新旧分解由 (4.3) 给出的核与余核的关系。为什么不能只根据矩阵的尺寸断言最小 Heegaard 属数？

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2。** 对 $M(0,1)\mathbin{\#}M(6,1)$ 给出本章的分块交叉矩阵并算出所有整数同调群。以右侧子午线为基写出 $H_2$ 的一个矩阵核生成元，并说明它为何来自既能在左侧又能在右侧填盘的边界同调类。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3。** 对 $M(2,1)\mathbin{\#}M(6,1)$ 和 $M(3,1)\mathbin{\#}M(4,1)$ 分别求 $H_1$ 的 Smith 因子，说明两群虽然都有十二个元素，却不同构。用一个具体元素的阶来区分。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4。** 在左侧某条子午线 $\alpha_k$ 的一个环形邻域作一次 Dehn 扭转，然后将所有 $\beta_j$ 同时施以这个扭转。证明交叉矩阵不变，并用 (4.2) 解释这一现象。允许采用两种方向中的任一种扭转，但要说明方向不会影响结论。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5。** 对例题 4.2 的矩阵 $\begin{pmatrix}2&2\\6&0\end{pmatrix}$，用 Mayer–Vietoris 的同一个计算改取 $\mathbb F_2,\mathbb F_3,\mathbb F_5$ 系数。分别求 $H_1$、$H_2$ 的维数，并说明为什么整数的 $H_2=0$ 不阻止某个模素数的 $H_2$ 非零。

</div>
