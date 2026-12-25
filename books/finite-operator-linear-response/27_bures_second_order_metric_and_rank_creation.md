# 第二十七章　状态只发生二阶秩变化，为什么 Bures 距离仍能在一阶长度尺度上读到它

第十九章的满秩态局部 Bures 度量可以用 SLD Fisher 信息表示。上一章却给出了一个边界态例子：一阶导数为零，邻近点的测量 Fisher 信息仍有非零极限。这是因为在核空间新加入的概率可以从二阶开始，但 Bures 距离是通过矩阵平方根计算长度，因而对这种概率具有不同的尺度。本章在有限维双侧二次可微曲线上精确分解局部 Bures 距离平方，并给出固定秩层和新生秩方向的区别。

## 27.1　展开密度矩阵，而不是假定其平方根在边界可微

设 $\rho(t)$ 为 $|t|<\delta$ 上的 $C^2$ 状态曲线，记
$$
 \rho(t)=\rho+tX+\frac{t^2}{2}Y+o(t^2),
 \qquad \rho=\operatorname{diag}(p_1,\ldots,p_n).
 \tag{27.1}
$$
这里 $X,Y$ 均自伴且迹为零。$P$、$Q$ 分别是 $\rho$ 的支撑与核投影，由上一章 $QXQ=0$。令 $A=P\rho P$ 在支撑空间上的限制正定，并沿用根保真度与 Bures 距离
$$
 F_{\rm root}(\rho,\sigma)=\operatorname{Tr}
                   (\rho^{1/2}\sigma\rho^{1/2})^{1/2},\qquad
 d_B^2(\rho,\sigma)=2-2F_{\rm root}(\rho,\sigma).
 \tag{27.2}
$$
即使 $\rho(t)$ 在 $t=0$ 处失去满秩，$\rho^{1/2}\rho(t)\rho^{1/2}$ 作用在核上的块始终为零，而其在 $P$ 上的块在零点为 $A^2>0$，因此只需在这个固定正定空间中平方根求导。不必声称整个曲线 $\rho(t)^{1/2}$ 在边界光滑。

记 $X_{PP}=PXP$ 等分块，定义核空间的二阶新增矩阵
$$
 \mathcal C=\frac12 Y_{QQ}-X_{QP} A^{-1}X_{PQ}.
 \tag{27.3}
$$

**引理 27.1（二阶新生块的非负性）。** $\mathcal C\succeq0$。若 $\rho(t)$ 在足够小的 $|t|$ 中秩恒等于 $\operatorname{rank}\rho$，则 $\mathcal C=0$。

**证明。** 对充分小的 $t$，$\rho_{PP}(t)>0$。密度矩阵半正定等价于它在核方向上的 Schur 补非负：
$$
 \rho_{QQ}(t)-\rho_{QP}(t)\rho_{PP}(t)^{-1}\rho_{PQ}(t)\succeq0.
$$
由 (27.1) 及 $X_{QQ}=0$，这个 Schur 补等于
$$
 \frac{t^2}2Y_{QQ}-t^2 X_{QP}A^{-1}X_{PQ}+o(t^2)
       =t^2\mathcal C+o(t^2).
$$
对非零 $t$ 除以 $t^2$ 并取极限，因半正定锥闭，得到 $\mathcal C\succeq0$。若秩恒等于正定支撑块的维数，则 Schur 补恒为零（通过块消元合同，矩阵秩为支撑块秩加 Schur 补的秩），上式二阶系数也必为零。$\square$

反向一般不成立：Schur 补有可能从四阶才出现，此时 $\mathcal C=0$ 但附近秩仍改变。这一二阶块只记录在当前尺度上可见的秩变化。

## 27.2　在正定支撑上作平方根的二阶微分

定义 $Z(t)=A^{1/2}\rho_{PP}(t) A^{1/2}$，其在零点等于 $A^2$ 并保持正定。正定平方根在此邻域是光滑函数：方程 $T^2=Z$ 在自伴矩阵空间关于 $T$ 的导数为 $H\mapsto AH+HA$（在 $T=A$ 点），在 $A$ 的特征基中各项乘 $p_i+p_j>0$，故可用隐函数定理得到所需光滑性，局部分支因正定性就是正平方根。设
$$
 Z(t)^{1/2}=A+tU+\frac{t^2}{2}W+o(t^2) .
$$
逐阶平方并比较 (27.1) 给
$$
 AU+UA=A^{1/2}X_{PP}A^{1/2},\qquad
 AW+WA=A^{1/2}Y_{PP}A^{1/2}-2U^2 .
 \tag{27.4}
$$
在支撑特征基（索引 $i,j\in P$）中，
$$
 U_{ij}=\frac{\sqrt{p_i p_j}\,X_{ij}}{p_i+p_j},\qquad
 \operatorname{Tr}U=\tfrac12\operatorname{Tr}X_{PP}=0 .
 \tag{27.5}
$$
第二式由 (26.1) 的切向量条件及迹为零得到。第二阶 Sylvester 方程的对角项再给
$$
 \begin{aligned}
 \operatorname{Tr}W
 &=\tfrac12\operatorname{Tr}Y_{PP}
                   -\sum_{i,j\in P} \frac{|U_{ij}|^2}{p_i}\\
 &=\tfrac12\operatorname{Tr}Y_{PP}
                   -\tfrac12\sum_{i,j\in P}\frac{|X_{ij}|^2}{p_i+p_j}.
 \end{aligned}
 \tag{27.6}
$$
最后等号使用 $|U_{ij}|^2/p_i=p_j|X_{ij}|^2/(p_i+p_j)^2$，交换两个指标并平均可将分子 $p_j$ 改成 $(p_i+p_j)/2$。这里所有分母都严格正。

## 27.3　SLD 度量和二阶新生秩的精确关系

**定理 27.2（边界 Bures 距离的精确二阶分解）。** 在 (27.1) 的条件下，
$$
 \lim_{t\to0}\frac{d_B^2(\rho,\rho(t))}{t^2}
    =\frac14\mathcal I_{\rm SLD}(\rho;X)+\operatorname{Tr}\mathcal C ,
 \tag{27.7}
$$
其中 $\mathcal I_{\rm SLD}$ 由 (26.5) 定义，$\mathcal C$ 由 (27.3) 定义。特别地，右侧不小于 $\mathcal I_{\rm SLD}/4$；在固定秩层上恰等于它。

**证明。** 根保真度仅由 $Z(t)^{1/2}$ 在 $P$ 上的迹给出，并且 $\operatorname{Tr}A=1$。用 (27.5)–(27.6)，
$$
 F_{\rm root}(\rho,\rho(t))
   =1+\tfrac{t^2}2\operatorname{Tr}W+o(t^2).
$$
因此由 (27.2)，目标极限为
$$
 -\operatorname{Tr}W
   =\tfrac12\operatorname{Tr}Y_{QQ}
            +\tfrac12\sum_{i,j\in P}\frac{|X_{ij}|^2}{p_i+p_j}
 \tag{27.8}
$$
（利用 $\operatorname{Tr}Y=0$）。另一方面，(26.5) 中正权的索引要么同时在 $P$ 内，要么一个在 $P$、另一个在 $Q$。两个非对角块由自伴性给相同模长贡献，所以
$$
 \frac14\mathcal I_{\rm SLD}
   =\tfrac12\sum_{i,j\in P}\frac{|X_{ij}|^2}{p_i+p_j}
            +\sum_{i\in P,j\in Q}\frac{|X_{ij}|^2}{p_i}.
 \tag{27.9}
$$
最后一和正是 $\operatorname{Tr}(X_{QP}A^{-1}X_{PQ})$。将 (27.3) 的迹加入 (27.9)，就得到 (27.8)，证明 (27.7)。非负性及固定秩的等号由引理27.1。$\square$

换言之，若已固定基点 $\rho$ 和一阶导数 $X$，不同的二阶曲线可能有不同的 Bures 局部长度系数。这是在边界上不可忽略的区别：在满秩态处没有核块，$\mathcal C$ 自然消失，所以重新得到第十九章的通常局部度量。对于秩亏态，其由一阶切向量确定的正规 SLD 信息，仍不必涵盖全部从 Bures 距离定义的二阶位移。

## 27.4　两个边界模型的直接检验

先取 $\rho(t)=\operatorname{diag}(1-t^2,t^2)$、$\rho=\operatorname{diag}(1,0)$。此处 $X=0$, $Y=\operatorname{diag}(-2,2)$，所以 $\mathcal I_{\rm SLD}=0$、$\operatorname{Tr}\mathcal C=1$。直接计算 (27.2)：
$$
 d_B^2(\rho,\rho(t))=2-2\sqrt{1-t^2}=t^2+O(t^4),
$$
与 (27.7) 完全相符。虽然两条概率的一阶导数均零，新生概率从二阶开始增长，平方根仍以 $|t|$ 的量级改变。

再取纯态旋转 $\rho(t)=|\psi(t)\rangle\langle\psi(t)|$，$\psi(t)=(\cos t,\sin t)^\mathsf T$。此曲线保持秩一，$X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$、$Y=\operatorname{diag}(-2,2)$。于是 $\mathcal I_{\rm SLD}=4$，但 $\frac12Y_{QQ}=1$ 恰被 $X_{QP}A^{-1}X_{PQ}=1$ 消去，故 $\mathcal C=0$。直接算得 $d_B^2=2-2|\cos t|=t^2+O(t^4)$。这一长度系数虽然与前例相同，来自的却完全是一阶支撑方向变化。两个例子若只看 $Y_{QQ}$ 都相同，只有减去由一阶耦合必然产生的部分 (27.3)，才能区分真正的新生秩和支撑旋转。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1　四阶新生概率。** 对 $\rho(t)=\operatorname{diag}(1-t^4,t^4)$，说明附近秩与基点秩不同，但 $\mathcal C=0$，并求 Bures 距离平方的领先阶。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2　可任意改变的新生系数。** 固定基点 $\rho=\operatorname{diag}(1,0)$ 与导数 $X=0$，考虑 $\rho_\gamma(t)=\operatorname{diag}(1-\gamma t^2,\gamma t^2)$，$\gamma\ge0$。证明它在充分小 $|t|$ 合法，并计算 (27.7) 的两部分。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3　旋转同时增加少量第二态概率。** 令 $\psi(t)=(\cos t,\sin t)^\mathsf T$、$\psi_\perp(t)=(-\sin t,\cos t)^\mathsf T$，取
$$
 \rho(t)=(1-\gamma t^2)|\psi(t)\rangle\langle\psi(t)|
           +\gamma t^2|\psi_\perp(t)\rangle\langle\psi_\perp(t)|,\quad\gamma>0.
$$
写出 $X,Y_{QQ}$、SLD 信息及新生块迹，直接核对 Bures 距离平方主项。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4　一阶最优测量与邻点 Fisher 信息。** 对习题27.2取 $\gamma>0$，算标准基测量在基点的常规 Fisher 信息及 $t\ne0$ 时的 Fisher 信息极限。该极限与 (27.7) 的系数有什么关系？

</div>

<div data-mb-exercise="ch27-ex05">

**27.5　固定秩曲线为何必须消掉 Schur 二阶项。** 对习题26.3构造的固定秩曲线，直接由展开给出 $Y_{QQ}/2$ 与 $X_{QP}A^{-1}X_{PQ}$ 的关系，并指出对一般支撑维数的证明来自哪一块矩阵。

</div>

[查看本章题解](SOLUTIONS.md#第二十七章)
