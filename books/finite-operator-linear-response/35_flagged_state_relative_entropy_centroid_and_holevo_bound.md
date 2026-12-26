# 第三十五章　标签与有限矩阵状态的互信息，如何约束测量读数及分量间的距离

上一章以混合熵缺口 $\chi=S(\bar\rho)-\sum_i p_iS(\rho_i)$ 描述概率标签与矩阵分量之间的相关性，严格证明 $0\le\chi\le H(p)$ 及其等号。本章将其表示为一个联合态与乘积态之间的相对熵，由一般有限 Kraus 映射单调性直接给出 Holevo 不等式。之后从相对熵的混合分解得到一个矩阵型中心极小原则与定量距离界，区分完全可辨与只能获得有限经典相关信息的情形。

## 35.1　块联合矩阵与乘积参考矩阵

沿用 (34.8)，标签 $X$ 为正权 $p_i$ 的有限集合，矩阵状态因子记为 $Q$。令
$$
 \Omega_{XQ}=\sum_i p_i|i\rangle\langle i|\otimes\rho_i,
 \quad
 \Omega_X=\operatorname{diag}(p_1,\ldots,p_m),
 \quad \bar\rho=\sum_i p_i\rho_i .
$$

**命题 35.1（互信息的相对熵形式）。**
$$
 D(\Omega_{XQ}\Vert\Omega_X\otimes\bar\rho)
     =S(\bar\rho)-\sum_i p_iS(\rho_i)=\chi .
 \tag{35.1}
$$

**证明。** 两个矩阵按标签正交分块，第 $i$ 块分别为 $p_i\rho_i,p_i\bar\rho$，由上一章的支撑关系，相对熵全部有限。块对角矩阵的对数在正支撑上按块计算，所以相对熵等于各块相对熵之和。对两个同乘 $p_i>0$ 的矩阵，支撑上的对数均添加 $(\log p_i)I$，在迹差中抵消，因此
$$
 D(p_i\rho_i\Vert p_i\bar\rho)=p_iD(\rho_i\Vert\bar\rho).
$$
求和并用 (34.3) 得 (35.1)。证毕。

这也给一个纯代数的相关性解释：若各分量相同，$\Omega_{XQ}=\Omega_X\otimes\bar\rho$，互信息为零；反之由上一章下界的取等判据，它们在正权支撑内必须相同。

## 35.2　有限测量是一个到经典坐标的 Kraus 映射

在 $Q$ 空间上设有限正算子值测量由矩阵 $M_y\succeq0$ 表示，$y=1,\ldots,L$，且 $\sum_yM_y=I$。对密度矩阵 $\rho_i$，第 $y$ 种结果的概率为
$$
 q_i(y)=\operatorname{tr}(\rho_i M_y),\qquad
 \bar q(y)=\sum_i p_iq_i(y)=\operatorname{tr}(\bar\rho M_y).
$$
因半正定矩阵的乘积迹非负，所以各项为非负，且和为一。这里 $q_i$ 是给定标签的条件结果分布，$\bar q$ 是忽略标签后的边缘分布。

定义相应的矩阵到对角矩阵的线性映射
$$
 \mathcal M(R)=\operatorname{diag}
                  (\operatorname{tr}RM_1,\ldots,\operatorname{tr}RM_L).
 \tag{35.2}
$$
该映射是有限 Kraus 映射：取 $Q$ 空间标准正交基 $\{e_k\}_{k=1}^d$ 和结果空间正交基 $\{|y\rangle\}_{y=1}^L$，构造
$$
 K_{yk}=|y\rangle\langle e_k|M_y^{1/2}.
$$
则 $\sum_{y,k}K_{yk}^*K_{yk}=\sum_yM_y=I$，并且
$\sum_{y,k} K_{yk}R K_{yk}^*=\mathcal M(R)$，
因为固定 $y$ 对 $k$ 求和给该块的迹 $\operatorname{tr}(M_y^{1/2}R M_y^{1/2})=\operatorname{tr}(RM_y)$。这使第三十二章的相对熵单调性适用于这一测量映射。

## 35.3　Holevo 不等式与完美标签区分

对经典联合分布 $r(i,y)=p_iq_i(y)$，其标签–结果互信息定义为
$$
 I(X;Y)=\sum_{i,y}p_iq_i(y)\log\frac{q_i(y)}{\bar q(y)}
       =\sum_i p_i D_{\rm cl}(q_i\Vert\bar q).
 \tag{35.3}
$$
零概率贡献取零；如果 $\bar q(y)=0$ 则所有正权 $q_i(y)=0$，相应项整列为零。于是它总有限。与上一章的混合熵缺口相比，经典互信息描述实际测量读数和标签的相关性。

**定理 35.2（有限测量的 Holevo 不等式）。** 对任意有限正算子值测量，
$$
 0\le I(X;Y)\le \chi\le H(p).
 \tag{35.4}
$$

**证明。** 对每个分量，应用定理32.4给出的有限 Kraus 相对熵单调性，
$$
 D_{\rm cl}(q_i\Vert\bar q)
 =D(\mathcal M(\rho_i)\Vert\mathcal M(\bar\rho))
 \le D(\rho_i\Vert\bar\rho).
$$
第一等式因两输出均为对角密度矩阵，矩阵相对熵退化为经典相对熵。乘 $p_i$ 并求和，(35.3) 加 (34.3) 给中间不等式。非负性来自各经典相对熵的非负性，最后一个不等式来自定理34.3。证毕。

这里 $\chi$ 是对任意测量均成立的统一上界，并不意味着总能找到测量正好达到 $\chi$。如果能从测量结果完全确定标签，则经典条件熵为零，也就是 $I(X;Y)=H(p)$；这一特殊情形有精确的矩阵刻画。

**推论 35.3（一次有限读数完美区分标签的条件）。** 存在一个有限测量使 $I(X;Y)=H(p)$，当且仅当混合中的全部正权分量支撑两两正交。

**证明。** 若存在这样的测量，由 (35.4) 及上下夹逼得 $\chi=H(p)$，于是上一章定理34.3的等号条件给支撑两两正交。反过来，若支撑正交，记 $P_i$ 为各分量支撑的正交投影，则 $\sum_iP_i\preceq I$。取测量 $\{P_i\}$ 并在需要时加入剩余算子 $I-\sum_iP_i$（若为零可省去）。在分量 $\rho_i$ 下，结果 $i$ 的概率为一，其他结果全零，因此测量结果唯一确定标签，互信息恰为 $H(p)$。证毕。

例如上一章的两个不正交纯态即使自身熵都为零，也有严格的 $\chi<H(p)$，所以任何有限测量的互信息都严格低于标签熵。其限制来自两态的重叠，不是由于某个具体测量恰好选得不好。

## 35.4　相对熵的矩阵中心分解

给任意同维密度矩阵 $\sigma$，研究有限状态集合到共同参考的加权相对熵代价 $\sum_i p_iD(\rho_i\Vert\sigma)$。

**定理 35.4（相对熵的中心恒等式）。** 扩展实数意义下，
$$
 \sum_i p_iD(\rho_i\Vert\sigma)
        =\chi+D(\bar\rho\Vert\sigma).
 \tag{35.5}
$$
因此在所有密度矩阵 $\sigma$ 上的唯一极小点为 $\sigma=\bar\rho$，最小值为 $\chi$。

**证明。** 若 $\operatorname{supp}\bar\rho\not\subseteq\operatorname{supp}\sigma$，右侧的相对熵为 $+\infty$。若全部 $\rho_i$ 的支撑都包含在 $\operatorname{supp}\sigma$ 内，由 (34.1) 或对核取交即可推出 $\bar\rho$ 的支撑也包含其中，矛盾。因此至少一个正权分量的相对熵为 $+\infty$，左侧也为无穷，恒等式成立。

若 $\operatorname{supp}\bar\rho\subseteq\operatorname{supp}\sigma$，则各项都有限。用 (34.1) 并按支撑约定展开，
$$
 \begin{aligned}
 \sum_i p_iD(\rho_i\Vert\sigma)
   &=\sum_i p_i\operatorname{tr}\rho_i\log\rho_i
                  -\operatorname{tr}\bar\rho\log\sigma\\
   &=S(\bar\rho)-\sum_i p_iS(\rho_i)
                 +\operatorname{tr}\bar\rho(\log\bar\rho-\log\sigma).
 \end{aligned}
$$
即得 (35.5)。最后由矩阵 Pinsker，迹一矩阵之间相对熵非负，且零当且仅当二者相同。故 $\bar\rho$ 唯一使第二项为零，也达到唯一最小值 $\chi$。证毕。

之所以把共同参考的最优选择称作中心，是因为相对熵的加权偏离可精确拆成分量的内部混合缺口与参考相对混合态的额外代价。这不是 Euclidean 方差恒等式，但具有类似的中心分解形式。特别，$\chi$ 不是某个参考矩阵的任意选择产生的，它有独立的凸极小表征。

## 35.5　分量间距离如何量化混合熵缺口

记迹距离 $\delta(\rho,\sigma)=\frac12\|\rho-\sigma\|_1$，第三十二章给 $D(\rho\Vert\sigma)\ge2\delta(\rho,\sigma)^2$。

**命题 35.5（迹距离的混合熵缺口下界）。**
$$
 \chi\ge2\sum_i p_i\delta(\rho_i,\bar\rho)^2
       \ge\frac12\sum_{i,j}p_ip_j\delta(\rho_i,\rho_j)^2 .
 \tag{35.6}
$$
对两个分量权 $p,1-p$，更明确地得到
$$
 \chi\ge2p(1-p)\delta(\rho_1,\rho_2)^2 .
 \tag{35.7}
$$

**证明。** 第一个不等式直接由 (34.3) 对每项使用矩阵 Pinsker。再令 $d_i=\delta(\rho_i,\bar\rho)$，迹范数的三角不等式给 $\delta(\rho_i,\rho_j)\le d_i+d_j$，进而
$$
 \sum_{i,j}p_ip_j\delta(\rho_i,\rho_j)^2
 \le2\sum_{i,j}p_ip_j(d_i^2+d_j^2)
 =4\sum_i p_i d_i^2.
$$
代回即得第二界。若只有两个分量，$\rho_1-\bar\rho=(1-p)(\rho_1-\rho_2)$、$\rho_2-\bar\rho=p(\rho_2-\rho_1)$，由迹范数齐次性得 $d_1=(1-p)\delta(\rho_1,\rho_2)$、$d_2=p\delta(\rho_1,\rho_2)$。代入第一界得到 (35.7)。证毕。

这说明混合熵缺口很小的分量集合在加权迹距离平方的意义下必须接近其共同中心。但不能由某个分量权重很小且总体缺口很小就断言该分量一定接近中心；定量界中权重 $p_i$ 真正参与了约束。

最后，上一章的熵连续性还可用于固定权重下的不确定量。对两组分量 $\rho_i,\widetilde\rho_i$ 和相同的权 $p_i$，令 $\delta_i=\delta(\rho_i,\widetilde\rho_i)$。则平均态间的迹距离不超过 $\bar\delta=\sum_i p_i\delta_i$，因为迹范数满足三角不等式。记第三十三章给出的单调有限维熵差上界为
$$
 F_d(t)=
 \begin{cases}
 h(t)+t\log(d-1),&0\le t\le1-1/d,\\
 \log d,&1-1/d\le t\le1
 \end{cases}
$$
（$d\ge2$，$d=1$ 时恒为零）。对混合熵缺口 $\chi,\widetilde\chi$，逐项用熵连续性证书及三角不等式得到
$$
 |\chi-\widetilde\chi|
 \le F_d(\bar\delta)+\sum_i p_i F_d(\delta_i).
 \tag{35.8}
$$
这明确区分平均态误差及每个分量熵的误差。由于 $F_d$ 含零端的对数行为，不能在秩亏边界直接假设混合熵缺口具有一个全局线性 Lipschitz 常数。

## 习题

<div data-mb-exercise="ch35-ex01">

**35.1　联合块相对熵。** 对等权两个正交纯态，求 $\chi$ 和 $\Omega_X\otimes\bar\rho$ 的四个本征值；直接按非零对角项计算 $D(\Omega_{XQ}\Vert\Omega_X\otimes\bar\rho)$，复核 (35.1)。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2　完全忽略标签的测量。** 对任何混合，设唯一测量结果对应 $M_1=I$，求 $q_i,\bar q,I(X;Y)$。说明这个测量能否普遍达到 Holevo 上界。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3　中心恒等式。** 设两个密度矩阵等权且 $\bar\rho=I_2/2$，共同参考取 $\sigma=\operatorname{diag}(3/4,1/4)$。用 (35.5) 写出相对熵加权代价与最小值 $\chi$ 的准确差。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4　两个状态的距离下界。** 设权为 $p=1/3,1-p=2/3$，且两分量迹距离为 $1/2$。利用 (35.7) 给 $\chi$ 的数值下界。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5　相同权重的混合缺口稳定性。** 对二维两个等权分量，若两组对应态之间的迹距离都至多 $1/10$，用 (35.8) 给出 $|\chi-\widetilde\chi|$ 的熵函数上界，说明为何允许秩亏分量。

</div>

[查看本章题解](SOLUTIONS.md#第三十五章)
