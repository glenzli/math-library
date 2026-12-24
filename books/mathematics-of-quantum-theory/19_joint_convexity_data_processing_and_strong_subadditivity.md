# 第十九章　丢掉一个因子为什么不会增加相对熵

知道相对熵非负，还不能说明两个状态的差异在取边缘之后一定变小。这个结论的障碍不在单个密度矩阵，而在两个矩阵同时混合时怎样比较它们的对数。本章换到矩阵构成的 Hilbert 空间，把两个参考矩阵放到左右乘法中，再通过一个等距嵌入将混合变成算子压缩。这样只需一个正定算子的逆矩阵不等式，便能从联合凸性一路得到强子可加性。

## 19.1 算子的负对数对压缩满足一个方向的不等式

约定对正定自伴算子使用 Loewner 序：$A\ge B$ 意为 $A-B$ 半正定。

**引理 19.1（逆与负对数的压缩）。** 设有限维 Hilbert 空间间有等距映射 $V$（$V^\dagger V=I$），$A>0$ 为目标空间算子，则
$$
 (V^\dagger A V)^{-1}\le V^\dagger A^{-1}V,\qquad
 -\log(V^\dagger A V)\le V^\dagger(-\log A)V .
 \tag{19.1}
$$

**证明。** 任一正定算子 $A$ 与向量 $u$ 满足
$$
 \langle u,A^{-1}u\rangle
 =\sup_y\bigl(2\operatorname{Re}\langle u,y\rangle-\langle y,Ay\rangle\bigr),
$$
因为右侧通过配平方在 $y=A^{-1}u$ 取最大。令 $u=Vx$；将右侧的 $y$ 限制为 $Vz$，所取上确界可能变小，但受限表达式就是 $2\operatorname{Re}\langle x,z\rangle-\langle z,V^\dagger AVz\rangle$，其上确界是 $\langle x,(V^\dagger AV)^{-1}x\rangle$。因此逆算子不等式成立。

对实数 $a>0$ 直接积得 $-\log a=\int_0^\infty[(a+t)^{-1}-(1+t)^{-1}]\,dt$。有限维正定算子的谱分解给同样的算子积分，收敛性由有限个正特征值保证。对 $A+tI$ 应用逆算子不等式，利用 $V^\dagger(A+tI)V=V^\dagger AV+tI$，并在两边减去相同的 $(1+t)^{-1}I$。积分保半正定序；因此得到负对数的不等式。

## 19.2 同时混合两个矩阵是怎样的压缩

对于正定密度矩阵 $\rho,\sigma$，令 $\mathcal M$ 为所有同尺寸复矩阵组成的 Hilbert 空间，内积 $\langle X,Y\rangle=\operatorname{tr}(X^\dagger Y)$。在此空间定义**相对模算子**
$$
 \Delta_{\sigma,\rho}(X)=\sigma X\rho^{-1}.
$$
它是正定自伴算子：取 $\sigma$ 的特征基 $a_i$ 与 $\rho$ 的特征基 $b_j$，矩阵 $a_i b_j^\dagger$ 组成 $\mathcal M$ 的规范基，并且其特征值为正数 $\sigma_i/\rho_j$，其中 $\sigma_i,\rho_j$ 指相应特征值。因此在这组基上直接取对数，有
$$
 (-\log\Delta_{\sigma,\rho})(X)=-(\log\sigma)X+X\log\rho,\qquad
 D(\rho\Vert\sigma)
 =\langle\rho^{1/2},(-\log\Delta_{\sigma,\rho})(\rho^{1/2})\rangle .
 \tag{19.2}
$$
这是将第一章矩阵状态上的非对易问题转换成一个普通正定自伴算子上的对数函数。

**定理 19.2（相对熵的联合凸性）。** 对密度矩阵对 $(\rho_j,\sigma_j)$ 及正权重 $p_j$（$\sum_jp_j=1$），令 $\bar\rho=\sum p_j\rho_j,\bar\sigma=\sum p_j\sigma_j$，则
$$
 D(\bar\rho\Vert\bar\sigma)\le\sum_j p_jD(\rho_j\Vert\sigma_j).
 \tag{19.3}
$$

**证明。** 先令所有密度矩阵正定。到矩阵 Hilbert 空间的直和定义映射
$$
 VX=\bigl(\sqrt{p_j}\,X\bar\rho^{-1/2}\rho_j^{1/2}\bigr)_j .
$$
它是等距：若计算 $\|VX\|^2$，每一项为 $p_j\operatorname{tr}(\rho_j^{1/2}\bar\rho^{-1/2}X^\dagger X\bar\rho^{-1/2}\rho_j^{1/2})$；循环移迹后求和，$\sum_j p_j\rho_j$ 与两侧的 $\bar\rho^{-1/2}$ 恰合成恒等，故等于 $\|X\|^2$。它还满足 $V\bar\rho^{1/2}=(\sqrt{p_j}\rho_j^{1/2})_j$。

设直和上的正定算子为 $\mathcal A=\bigoplus_j\Delta_{\sigma_j,\rho_j}$。用矩阵内积核对压缩：对于任意 $X,Y$，
$$
 \begin{aligned}
 \langle VX,\mathcal A VY\rangle
 &=\sum_jp_j\operatorname{tr}\bigl(
 \rho_j^{1/2}\bar\rho^{-1/2}X^\dagger
 \sigma_jY\bar\rho^{-1/2}\rho_j^{-1/2}\bigr)\\
 &=\operatorname{tr}(X^\dagger\bar\sigma Y\bar\rho^{-1}).
 \end{aligned}
$$
所以 $V^\dagger\mathcal A V=\Delta_{\bar\sigma,\bar\rho}$。将引理 19.1 的负对数不等式用于此压缩，再在向量 $\bar\rho^{1/2}$ 上取二次型，右侧因 $V$ 的具体值按直和分解，左侧因 (19.2) 就是混合对的相对熵，得到 (19.3)。

还需处理奇异矩阵。将每个态 $\rho$ 替为 $\rho_\epsilon=(1-\epsilon)\rho+\epsilon I/d$，$\sigma$ 类似。矩阵混合与此正则化交换。由谱分解，$\operatorname{tr}(\rho_\epsilon\log\rho_\epsilon)$ 收敛到原来的第一项；第二项可在原 $\sigma$ 的谱基上求和。在正特征值处逐项收敛；在核上，若原 $\rho$ 对这些方向的总权为正，负对数项趋于正无穷；若总权为零，只有 $\epsilon/d$ 乘 $\log(\epsilon/d)$，趋于零。故正则化后的相对熵恰收敛到 (18.1) 的扩展值。对已证的正定不等式令 $\epsilon\downarrow0$ 即得一般结论，包括无穷右端。

## 19.3 从联合凸性到偏迹、再到一般通道

**定理 19.3（数据处理不等式）。** 对任意有限维完全正且保迹的线性映射 $\Phi$，有
$$
 D(\Phi(\rho)\Vert\Phi(\sigma))\le D(\rho\Vert\sigma).
 \tag{19.4}
$$

**证明。** 先证明在乘积空间 $A\otimes B$ 上舍去 $B$ 的情形。设 $B$ 的维数为 $d$，取编号 $0,\ldots,d-1$ 的规范基，令酉矩阵 $X$ 循环移动一个基指标，$Z$ 在编号 $a$ 上乘 $e^{2\pi\mathrm i a/d}$。对任意矩阵 $M$，
$$
 \frac1{d^2}\sum_{j,k=0}^{d-1}
 (I\otimes X^jZ^k)M(I\otimes X^jZ^k)^\dagger
   =\operatorname{tr}_B(M)\otimes I_B/d .
$$
只需对 $B$ 的矩阵单位检查：相位平均杀掉非对角矩阵单位，循环移动平均将每个对角矩阵单位摊成 $I_B/d$。对 $M$ 整体线性延拓即得。

于是把同一套酉平均同时作用于 $\rho,\sigma$，用定理 19.2 的联合凸性与相对熵在共同酉共轭下不变（由谱函数和迹循环性得到），再用上章张量积的可加性，得到 $D(\operatorname{tr}_B\rho\Vert\operatorname{tr}_B\sigma)\le D(\rho\Vert\sigma)$。一般通道则用第七、八章已经得到的有限维等距表示 $\Phi(M)=\operatorname{tr}_{\mathcal E}(WM W^\dagger)$，其中 $W^\dagger W=I$。同时将两个密度矩阵送到同一等距像中，非零谱与支撑关系均保持，故相对熵不变；舍弃环境后应用刚得到的偏迹不等式，即得 (19.4)。

此结论的历史出处参见 [Lindblad, Completely positive maps and entropy inequalities (1975)](https://doi.org/10.1007/BF01609396)。

## 19.4 三个因子的强子可加性

**推论 19.4（强子可加性）。** 对任意三因子有限维联合态 $\rho_{ABC}$，记 $S(AB)$ 为相应边缘态的熵，则
$$
 S(AB)+S(BC)\ge S(B)+S(ABC).
 \tag{19.5}
$$

**证明。** 对两个态 $\rho_{ABC}$、$\rho_A\otimes\rho_{BC}$ 同时取 $C$ 偏迹，得到 $\rho_{AB}$、$\rho_A\otimes\rho_B$。由定理 19.3，前一对的相对熵至少是后一对。两者都有限，因为每一对都是上一章 (18.5) 所描述的联合态与乘积边缘。代入 (18.5) 得 $S(A)+S(BC)-S(ABC)\ge S(A)+S(B)-S(AB)$；消去 $S(A)$ 即得。原始结果见 [Lieb 与 Ruskai 的强子可加性论文](https://doi.org/10.1063/1.1666274)。

也可写为 $S(AB)-S(B)\ge S(ABC)-S(BC)$，表示增加条件因子后条件熵不能增大。这个结论并不要求各个条件熵本身非负；纠缠纯态就已经能有负的两因子条件熵。

## 习题

<div data-mb-exercise="ch19-ex01">

取 $A=\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$，$V:\mathbb C\to\mathbb C^2$ 为第一坐标嵌入。分别计算引理 19.1 的左右两侧，说明两个不等式在此例都是严格的。

</div>

<div data-mb-exercise="ch19-ex02">

令 $\mathcal E$ 将矩阵只保留选定规范基中的对角。证明 $D(\rho\Vert\mathcal E(\rho))=S(\mathcal E(\rho))-S(\rho)$。对 $\rho=\left(\begin{smallmatrix}1/2&c\\c&1/2\end{smallmatrix}\right)$，$c$ 为实且 $|c|\le1/2$，给出这个熵差及等号条件。

</div>

<div data-mb-exercise="ch19-ex03">

取乘积态 $\rho=\rho_A\otimes\rho_B$、$\sigma=\sigma_A\otimes\sigma_B$ 并假定两个因子的相对熵有限。用上章公式给出取 $B$ 偏迹时 (19.4) 的损失量；精确辨认该情形的等号条件。

</div>

<div data-mb-exercise="ch19-ex04">

在三个二维因子的乘积空间上，取纯态 $\rho=vv^\dagger$，$v=(|000\rangle+|111\rangle)/\sqrt2$。逐项计算 (19.5)，说明其不等式是否严格。

</div>

<div data-mb-exercise="ch19-ex05">

令 $(P_j)$ 为有限维空间的一组两两正交的投影，$\sum P_j=I$。对两个密度矩阵令 $p_j=\operatorname{tr}(P_j\rho)$、$q_j=\operatorname{tr}(P_j\sigma)$。从定理 19.3 推出这些经典概率的相对熵不超过 $D(\rho\Vert\sigma)$，并解释若某个 $q_j=0<p_j$ 时应如何理解。

</div>
