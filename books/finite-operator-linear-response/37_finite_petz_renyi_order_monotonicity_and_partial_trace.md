# 第三十七章　Petz 型 Rényi 散度的参数顺序与偏迹单调性：从谱概率到非交换迹幂

上一章建立了正矩阵迹幂 $Q_p(A,B)=\operatorname{tr}A^pB^{1-p}$ 在不同指数下的联合凸凹性。这里在严格正定迹一矩阵上定义对数形式的 Rényi 型散度。我们将先用两个谱基的重叠系数，将它表示成一对有限 classical 概率律的对数矩，再由凸性证明散度随阶数非减并在阶数一处回到普通相对熵。然后用上一章的非交换矩阵联合凸凹性证明偏迹及分块去相干时的单调性，明确这些证明实际适用的指数和支撑假设。

## 37.1　迹幂与两谱基定义的辅助概率

设 $\rho,\sigma>0$ 为同维迹一矩阵，正特征值及相应标准正交基分别写成

$$
 \rho=\sum_i a_i u_i u_i^*,\qquad
 \sigma=\sum_j b_j v_j v_j^* .
$$

因两基都是标准正交基，$w_{ij}=|\langle u_i,v_j\rangle|^2$ 为双随机矩阵，即所有行、列之和均为一。对索引对 $(i,j)$ 定义辅助概率

$$
 P_{ij}=a_i w_{ij},\qquad B_{ij}=b_j w_{ij}.
 \tag{37.1}
$$

它们总和均为一。若 $w_{ij}=0$，则两个概率都为零，可直接从辅助状态空间中删除；其余状态两个概率都严格正。由两谱分解，

$$
 Q_p(\rho,\sigma)=\operatorname{tr}\rho^p\sigma^{1-p}
       =\sum_{i,j}a_i^pb_j^{1-p}w_{ij}
       =\sum_{w_{ij}>0}P_{ij}^p B_{ij}^{1-p}.
 \tag{37.2}
$$

这对任意实数 $p$ 成立，因为原特征值正，使负幂也定义良好。这个辅助概率表示只是一种计算迹幂标量的工具；并不表示能把所有非交换矩阵的操作还原为固定共同基中的经典概率变换。例如改变 $\rho$ 或 $\sigma$ 会同时改变谱值和重叠系数。

对 $p>0,p\ne1$，定义 Petz 型 Rényi 散度为

$$
 D_p(\rho\Vert\sigma)=
       \frac{\log Q_p(\rho,\sigma)}{p-1}.
 \tag{37.3}
$$

因为 $Q_p$ 是正实数，式中对数合法。稍后定义 $D_1$ 为它的连续延拓。这里特指 Petz 迹幂形式；不与其他非交换 Rényi 散度（例如把参考矩阵幂放在两侧的形式）混淆。

## 37.2　对数矩凸性证明非负性和参数顺序

设 $Y_{ij}=\log(a_i/b_j)=\log(P_{ij}/B_{ij})$，把它视为在辅助概率 $P$ 下的有限实随机变量。由 (37.2)，

$$
 F(t):=\log Q_{1+t}(\rho,\sigma)
      =\log\sum_{w_{ij}>0}P_{ij}e^{tY_{ij}}.
 \tag{37.4}
$$

有限项保证对任意实 $t$ 光滑。令 $P_t$ 是按 $e^{tY}$ 倾斜归一化后的辅助概率，则

$$
 F'(t)=\mathbb E_{P_t}Y,\qquad
 F''(t)=\operatorname{Var}_{P_t}(Y)\ge0,\qquad F(0)=0 .
 \tag{37.5}
$$

所以 $F$ 凸。若 $Y$ 并非在所有正概率状态上常值，则方差对所有 $t$ 严格正，因此 $F$ 严格凸。由凸性，过原点的有向割线斜率 $F(t)/t$ 随 $t$（$t\ne0$）非减，且其在零处极限为 $F'(0)$；这一事实对负 $t$ 和正 $t$ 均成立，因为对于凸函数，斜率随区间端点的增加而非减（跨过零时通过导数连接两侧）。

**定理 37.1（参数单调性和阶数一极限）。** 对严格正定迹一的 $\rho,\sigma$，函数 $p\mapsto D_p(\rho\Vert\sigma)$ 在 $p>0$ 上非减，当 $p=1$ 以连续极限定义，并且

$$
 \lim_{p\to1}D_p(\rho\Vert\sigma)
              = D_1(\rho\Vert\sigma)
              =\operatorname{tr}\rho(\log\rho-\log\sigma).
 \tag{37.6}
$$

同时 $D_p\ge0$ 且等号当且仅当 $\rho=\sigma$。若 $\rho\ne\sigma$，则参数单调性严格。

**证明。** 由 (37.4)，$D_p=F(p-1)/(p-1)$，故非减及连续极限由凸函数割线性质得到。计算

$$
 F'(0)=\sum_{ij}a_i w_{ij}(\log a_i-\log b_j)
      =\operatorname{tr}\rho\log\rho-\operatorname{tr}\rho\log\sigma,
$$

利用行和一及谱分解，即得 (37.6)。

由于 $F(-1)=\log\sum_{ij}B_{ij}=0$，且 $F(0)=0$，从 $-1$ 到零的割线斜率为零。对 $-1<t<0$，凸性给 $F(t)\le0$，除以负 $t$ 得 $F(t)/t\ge0$；对 $t>0$，割线斜率不小于从 $-1$ 到零的斜率零，故同样非负，零点的导数亦非负。当 $F$ 严格凸时，两个区域中的不等式均严格，零处导数也严格大于零（严格正二阶导数使导数严格增加）。同理全部参数的有向割线斜率严格增加。

剩下核查何时 $Y$ 常值。若在所有 $w_{ij}>0$ 上 $a_i/b_j$ 都等于某个常数，则 $P$ 是 $B$ 的该常数倍，但两者和都为一，故常数为一。从而只要 $u_i$ 与 $v_j$ 重叠非零，就有 $a_i=b_j$。于是 $\sigma u_i=\sum_j b_j v_j\langle v_j,u_i\rangle=a_i u_i$，对每个 $i$ 成立；故 $\sigma=\rho$。反之若 $\rho=\sigma$，则直接有 $Q_p=1$，$D_p=0$，同时 $Y$ 常值。证毕。

这甚至对 $p>2$ 的正定输入给参数顺序及非负性，因为辅助概率对数矩论证本身并没有用算子幂的凸性。但是下一节的数据处理结论只在已经证明了适当联合凸凹性的指数区间内推出，切勿将两种单调性混为一谈。

## 37.3　产品共同因子和酉变换

对任何酉变换 $U$，有 $(U\rho U^*)^p=U\rho^pU^*$、$(U\sigma U^*)^{1-p}=U\sigma^{1-p}U^*$，由迹循环性，

$$
 Q_p(U\rho U^*,U\sigma U^*)=Q_p(\rho,\sigma).
$$

另外若 $\eta>0$ 为另一因子的迹一矩阵，由上一章习题36.5，

$$
 Q_p(\rho\otimes\eta,\sigma\otimes\eta)
       =Q_p(\rho,\sigma)\operatorname{tr}\eta=Q_p(\rho,\sigma).
 \tag{37.7}
$$

所以 $D_p$ 同样在共同酉变换、共同张量因子下保持。对 $p=1$，由连续延拓或第三十一章相对熵对应性质仍成立。这些简单不变性与联合凸凹性一起将用于偏迹。

## 37.4　偏迹下的数据处理不等式

设 $\rho,\sigma>0$ 是有限张量积空间 $\mathcal H\otimes\mathcal K$ 上的迹一矩阵，记 $\rho_\mathcal H=\operatorname{tr}_{\mathcal K}\rho$、$\sigma_\mathcal H=\operatorname{tr}_{\mathcal K}\sigma$。严格正定性及迹一由偏迹保持（对任意非零 $x\in\mathcal H$，用 $\mathcal K$ 标准基上的二次型求和严格正）。

**定理 37.2（Petz 型散度的有限偏迹单调性）。** 对 $0<p<1$ 或 $1<p\le2$，

$$
 D_p(\rho_\mathcal H\Vert\sigma_\mathcal H)
            \le D_p(\rho\Vert\sigma).
 \tag{37.8}
$$

对 $p=1$ 的连续延拓也成立。

**证明。** 令 $n=\dim\mathcal K$。由第三十一章引理31.3，存在 $\mathcal K$ 上的一组有限个酉矩阵（循环移位和对角相位矩阵的乘积），共同作用在两个输入上的均匀酉平均分别给
$\rho_\mathcal H\otimes I_n/n$ 和 $\sigma_\mathcal H\otimes I_n/n$。由上一章定理36.2 以及 $Q_p$ 酉不变性，

$$
 Q_p(\rho_\mathcal H\otimes I_n/n,
       \sigma_\mathcal H\otimes I_n/n)
 \begin{cases}
 \ge Q_p(\rho,\sigma),&0<p<1,\\
 \le Q_p(\rho,\sigma),&1<p\le2 .
 \end{cases}
$$

使用共同张量因子不变性 (37.7)，左侧即 $Q_p(\rho_\mathcal H,\sigma_\mathcal H)$。再取对数，注意 $0<p<1$ 时 $p-1<0$，所以必须翻转不等式方向；$1<p\le2$ 时分母为正，方向保持。两种情形最终给出同一个式 (37.8)。对 $p\to1$，因所有输入及偏迹正定，可用定理37.1 的连续延拓得 $p=1$ 的结论。证毕。

另一常见操作是固定一组相互正交投影 $\sum_j P_j=I$ 后进行 $\Pi(\rho)=\sum_jP_j\rho P_j$。由第三十一章的相位酉平均证明，$\Pi$ 也是有限个共同酉变换的均匀平均。因此完全同样由定理36.2 得

$$
 D_p(\Pi(\rho)\Vert\Pi(\sigma))
            \le D_p(\rho\Vert\sigma)\qquad(0<p\le2).
 \tag{37.9}
$$

这里 $p=1$ 仍按连续延拓。分块去相干是保持原空间而去除不同块之间的项，偏迹则改变维数；二者的证明各自依赖相应的酉平均表示。本章没有声称在更广的 $p>2$ 区间也有这些数据处理公式，也没有在尚未规定负幂支撑条件的奇异参考矩阵上直接使用它们。

## 37.5　对角二状态例和参数极限

若 $\rho=\operatorname{diag}(3/4,1/4)$、$\sigma=I_2/2$，两矩阵交换，则 (37.2) 退化为

$$
 Q_p=(1/2)^{1-p}[(3/4)^p+(1/4)^p]
     =\frac{(3/2)^p+(1/2)^p}{2}.
$$

所以

$$
 \begin{aligned}
 D_{1/2}&=-2\log[(\sqrt{3/2}+\sqrt{1/2})/2],\\
 D_1&=\tfrac34\log(3/2)+\tfrac14\log(1/2),\\
 D_2&=\log(5/4).
 \end{aligned}
$$

由定理37.1，三者严格按此顺序递增。这个简单可交换例子可直接检查参数单调性，但一般非交换情形的偏迹单调性仍需要第37.4节的矩阵理论，而不能仅靠此例的标量计算。

在严格正定的有限维情形，还有直接的极限 $p\to+\infty$。由 $F(t)=\log\sum P_{ij}e^{tY_{ij}}$，令 $M=\max_{\{w_{ij}>0\}}Y_{ij}$，取达到该最大值的任一个正概率状态 $P_{i_0j_0}$。对 $t>0$，

$$
 tM+\log P_{i_0j_0}\le F(t)\le tM .
$$

因此除以 $t$ 并取极限，得到

$$
 \lim_{p\to+\infty}D_p(\rho\Vert\sigma)
        =\max_{\{w_{ij}>0\}}\log(a_i/b_j).
 \tag{37.10}
$$

这个表达式只针对本章定义的 Petz 型散度及全正输入，不能无条件认作其他非交换 Rényi 散度的无穷阶极限。值得注意即使多个特征值简并，虽然重叠系数随基的选择可能变化，但在同一对特征子空间中的谱比恒定，其是否有正的总重叠只取决于两个子空间是否正交，故 (37.10) 与所选谱基无关。

**小结。** 对数谱重叠的矩表示把 Petz 型散度的参数非减、非负性及阶数一极限变成有限概率对数矩的凸性问题。偏迹与去相干的数据处理则使用迹幂关于矩阵输入的联合凸凹性，真正处理了非交换情形；这两类结果的证明机制和适用指数范围不同。

## 习题

<div data-mb-exercise="ch37-ex01">

取 $\rho=\sigma$, 证明任意 $p>0$ 的 $Q_p=1,D_p=0$，并说明辅助随机变量 $Y$ 在正概率状态上的取值。

</div>

<div data-mb-exercise="ch37-ex02">

取 $\rho=\operatorname{diag}(2/3,1/3)$、$\sigma=I_2/2$，求 $Q_2,D_2$ 及 $D_1$，验证定理37.1 给出的顺序。

</div>

<div data-mb-exercise="ch37-ex03">

对严格正定迹一的 $\rho_0,\sigma_0$，令 $\rho=\rho_0\otimes\eta,\sigma=\sigma_0\otimes\eta$，其中 $\eta>0$ 且迹一。证明忽略第二张量因子时 (37.8) 取等。

</div>

<div data-mb-exercise="ch37-ex04">

设两状态严格正定且满足 $0<p<1$。已知同时作某个有限共同酉平均后 $Q_p$ 增加，为什么对应的 $D_p$ 反而减少？对 $1<p\le2$ 又是什么情况？

</div>

<div data-mb-exercise="ch37-ex05">

取 $\rho=\operatorname{diag}(3/4,1/4)$，令 $\sigma=U\operatorname{diag}(2/3,1/3)U^*$，其中 $U=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$。求本章散度的无穷阶极限 (37.10)。

</div>
