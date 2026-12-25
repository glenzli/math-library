# 第三十三章　三种以上标签的热阈值，何时也有能量下降

把图像中几类区域各自模糊，再给每个位置贴上获票最多的标签，是两相半阈值法的自然推广。若不同标签之间的界面有不同代价，就不能只比较谁的票最多：应给每类边界指定一张权重表，再决定节点应贴哪种标签。本章找出使这种决策真的拥有递减能量的一个精确矩阵条件。

## 33.1　标签、张力与非局部代价

取单位平坦二维环面 $\mathbb T^2$ 以避免无穷总面积，积分采用体积一的 Lebesgue 测度。它的周期热核 $K_t$ 可由平面归一化 Gaussian 对 $\mathbb Z^2$ 平移求和得到；此核为偶、质量一，卷积有半群律，且 Fourier 乘子是 $e^{-4\pi^2|k|^2 t}$，$k\in\mathbb Z^2$。记号 $K_t*f$ 仍表示卷积。一个分割是 $q\ge2$ 个可测指示函数 $u_i$，$\sum_i u_i=1$ 几乎处处。允许某标签暂时为空。

给定对称矩阵 $\Sigma=(\sigma_{ij})$，$\sigma_{ii}=0$、$\sigma_{ij}\ge0$。$\sigma_{ij}$ 是标签 $i,j$ 接触的相对界面代价。定义
$$
 \begin{aligned}
 E_t(\boldsymbol u)
     &=\tfrac12\sum_{i,j}\sigma_{ij}\int u_i(K_t*u_j),\\
 \mathcal D_t(\boldsymbol u,\boldsymbol v)
     &=-\tfrac12\sum_{i,j}\sigma_{ij}
                           \int (u_i-v_i)K_t*(u_j-v_j).
 \end{aligned}
 \tag{33.1}
$$
前式非负。后式的符号需要检查：当标签同时变化，分量之间的相互作用不能像二相情况那样直接看作一个平方。

设 $\Sigma$ 满足零总和上的条件负半定性：
$$
                 z^\mathsf T\Sigma z\le0
                        \quad\text{对所有实 }z\text{ 且 }\sum_i z_i=0 .
 \tag{33.2}
$$
由于 $\sum_i(u_i-v_i)=0$，卷积后仍为零。用热核半群将 (33.1) 后式写为
$-\tfrac12\int z(x)^\mathsf T\Sigma z(x)\,dx$，其中 $z_i=K_{t/2}*(u_i-v_i)$。由 (33.2)，它非负。若该条件在非零零总和向量上严格，则 $\mathcal D_t=0$ 要求所有 $z_i=0$；由周期热核乘子非零，进而得 $\boldsymbol u=\boldsymbol v$ 几乎处处。

## 33.2　用最小代价选择标签

**定理 33.1（多标签阈值与能量不增）。** 对给定分割 $\boldsymbol v$，令
$$
                 \Psi_i(x)=\sum_j\sigma_{ij}(K_t*v_j)(x).
$$
在每点取一个 $\Psi_i$ 最小的标签，得到 $\boldsymbol u_+$（例如在并列时选编号最小者）。它极小化 $E_t(\boldsymbol u)+\mathcal D_t(\boldsymbol u,\boldsymbol v)$，且在 (33.2) 下满足
$$
           E_t(\boldsymbol u_+)+\mathcal D_t(\boldsymbol u_+,\boldsymbol v)
                                  \le E_t(\boldsymbol v).
 \tag{33.3}
$$

**证明。** 热核对称，且 $\Sigma$ 对称，所以展开后关于 $\boldsymbol u$ 的二次项消去，
$$
      E_t(\boldsymbol u)+\mathcal D_t(\boldsymbol u,\boldsymbol v)
                   =\sum_i \int u_i(x)\Psi_i(x)\,dx - E_t(\boldsymbol v).
$$
逐点只能选一种标签，故所述选择使积分极小；有限个连续代价也使该规则可测。取原分割作比较，再用非负性得到 (33.3) 和能量不增。$\square$

若所有不同标签之间的权重都相同，为 $\sigma>0$，则 $\Psi_i=\sigma(1-K_t*v_i)$，所以应选热模糊响应最大的标签。此时任意零总和 $z$ 有 $z^\mathsf T\Sigma z=-\sigma\sum_i z_i^2$，因此只要分割真正改变，能量就严格下降。二标签等权时这一投票规则就是上一章阈值法（允许同一种并列规则）。

## 33.3　把权重表画成一组欧氏点

条件 (33.2) 还有一个不用直接检验许多 $z$ 的表述。

**命题 33.2（平方距离嵌入）。** 对称、对角为零的 $\Sigma$ 满足 (33.2)，当且仅当存在有限维欧氏空间中的点 $p_1,\ldots,p_q$，使
$$
                              \sigma_{ij}=|p_i-p_j|^2 .
 \tag{33.4}
$$

**证明。** 若已有这些点，展开平方并用 $\sum_i z_i=0$，得
$z^\mathsf T\Sigma z=-2|\sum_i z_i p_i|^2$，从而 (33.2) 成立。反过来，把最后一个点预定为原点，对 $i,j<q$ 定义 $G_{ij}=(\sigma_{iq}+\sigma_{jq}-\sigma_{ij})/2$。给任何 $x\in\mathbb R^{q-1}$，令 $z=(x_1,\ldots,x_{q-1},-\sum x_i)$。直接展开有 $x^\mathsf T Gx=-z^\mathsf T\Sigma z/2\ge0$，所以 $G$ 半正定。取一组向量 $p_i$ 使其 Gram 矩阵为 $G$（例如取 $G^{1/2}$ 的列），补 $p_q=0$，即有 $|p_i-p_j|^2=G_{ii}+G_{jj}-2G_{ij}=\sigma_{ij}$，包括某个指标为 $q$ 的情形。$\square$

因此选标签也可写作一个几何操作：令 $\bar p(x)=\sum_j p_j(K_t*v_j)(x)$，即把整个图上的嵌入向量作热平均。由权重和为一，
$$
    \Psi_i(x)=|p_i-\bar p(x)|^2
              +\sum_j|p_j|^2(K_t*v_j)(x)-|\bar p(x)|^2 .
$$
后两项与 $i$ 无关，所以给 $x$ 贴最近的 $p_i$ 标签。对三个标签，存在这样的点当且仅当 $\sqrt{\sigma_{12}},\sqrt{\sigma_{23}},\sqrt{\sigma_{31}}$ 能作三角形的边长（允许退化）。这是离散能量证书的代数条件，不是说所有连续界面模型都遵守相同的接触角关系。

**例：非负权重不够。** 取 $\sigma_{12}=\sigma_{13}=1$、$\sigma_{23}=5$。此时 $z=(-2,1,1)$ 的总和为零，但 $z^\mathsf T\Sigma z=2>0$；对应的 $\sqrt5>2$，也画不成平方距离三角形。虽然逐点取最小标签仍极小化线性表达式，非负惩罚的证明已不适用。只凭这个反例不能断言每个具体的迭代都增能，它说明不能把 (33.2) 偷换成逐项非负。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1　平方距离的变动惩罚。** 若 $\sigma_{ij}=|p_i-p_j|^2$，将 $\mathcal D_t$ 直接改写成两张图的向量嵌入热平滑差的平方范数。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　从多标签回到半阈值。** 对两个标签、对称张力 $\sigma>0$，用 $v_2=1-v_1$ 比较两个 $\Psi_i$，并核对这个两相能量是 (32.1) 中 $E_t$ 的 $\sigma$ 倍。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　三个给定代价的 Gram 矩阵。** 令 $\sigma_{13}=\sigma_{23}=1$、$\sigma_{12}=3$。以第三点为原点构造 $G$，求其特征值。若把 $\sigma_{12}$ 改成四或五，条件 (33.2) 分别怎样？

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　最近标签能否唯一。** 取三个点 $p_1=-1,p_2=0,p_3=1$，某处三项平滑后的权重为 $(0.1,0.3,0.6)$。选哪个标签？若权重改为 $(0.15,0.25,0.60)$ 又如何？同时核对这组三个嵌入点是否满秩到能使 (33.2) 严格。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　不能保证非负的惩罚确实可为负。** 取 33.3 节最后那个不能嵌入的张力表。在单位环面上让 $\boldsymbol v$ 全为标签一，而 $\boldsymbol u$ 把面积各半分给标签二和三。求 $t\to\infty$ 时 $\mathcal D_t(\boldsymbol u,\boldsymbol v)$ 的极限，判断是否为负。

</div>

[查看习题解答](SOLUTIONS.md#第三十三章)
