# 第四十六章　固定边界的高斯自由场，为什么能够把区域内部的涨落和外部条件分开

第四十二、四十三章从图的二次能量建立离散高斯自由场，并使用谱计算其高度差和绝对高度方差。之前去掉整体常数方向的方法是均值为零或单点锚定。现在指定一个非空顶点集合上的高度作为边界条件，再观察内部的随机高度。由于二次 Gibbs 权重可以精确配方，区域内的随机部分可与其外部决定的调和延拓分离。这个域 Markov 性质进一步给出协方差关于区域包含关系的单调性，是建立有限区域 Green 核及后续大尺度高斯场结构的基础。

## 46.1　固定边界的 Gibbs 场

沿用第四十二章有限连通无向图 $G=(V,E)$，边权 $w_{xy}=w_{yx}\ge0$，若无边则权为零，边上正权。记度 $d_x=\sum_{y\ne x}w_{xy}$，图 Laplace 矩阵 $L$ 满足
$$
 (Lf)(x)=\sum_y w_{xy}(f(x)-f(y)),\qquad
 f^{\mathsf T}Lf=\sum_{\{x,y\}\in E}w_{xy}(f(x)-f(y))^2.
 \tag{46.1}
$$
取非空真子集 $B\subset V$ 为固定边界，内部为 $D=V\setminus B$。写矩阵块 $L_{DD},L_{DB},L_{BD},L_{BB}$（例如 $L_{DB}$ 取内部行、边界列）。若 $f_D$ 延拓至 $B$ 为零，$f_D^{\mathsf T}L_{DD} f_D=f^{\mathsf T}Lf$；右边为零迫使连通图上的 $f$ 为常数，再由非空边界零值知常数为零。因此 $L_{DD}$ 严格正定。

给定边界实值函数 $\eta\in\mathbb R^B$，固定 $\beta>0$，定义随机内部高度 $X_D$ 的 Gibbs 密度
$$
 d\mu_\eta(x_D)=Z_\eta^{-1}e^{-\beta \mathcal E(x_D,\eta)}dx_D,
 \quad \mathcal E\left(\begin{pmatrix}x_D\\\eta\end{pmatrix}\right)
 =\frac12\begin{pmatrix}x_D\\\eta\end{pmatrix}^{\mathsf T}
       L\begin{pmatrix}x_D\\\eta\end{pmatrix}.
 \tag{46.2}
$$
由于 $L_{DD}$ 正定，这一密度可归一化。记 $h=(h_D,\eta)$ 是由
$$
 L_{DD}h_D+L_{DB}\eta=0
 \tag{46.3}
$$
唯一决定的延拓；它称为内部 $D$ 上的调和延拓，即 $(Lh)_x=0$ 对 $x\in D$。

**定理 46.1（边界场的确定性调和部分与 Gaussian 涨落）。** 有
$$
 X_D=h_D+\Phi_D,\quad
 \Phi_D\sim N(0,\beta^{-1}L_{DD}^{-1}).
 \tag{46.4}
$$
因此内部协方差与固定边界值 $\eta$ 无关；且
$$
 Z_\eta=e^{-\beta\mathcal E(h)}
          \left(\frac{2\pi}{\beta}\right)^{|D|/2}
          (\det L_{DD})^{-1/2}.
 \tag{46.5}
$$

**证明。** 令 $\phi$ 在 $D$ 为 $x_D-h_D$、在 $B$ 为零。展开二次能量，
$\mathcal E(h+\phi)=\mathcal E(h)+h^{\mathsf T}L\phi+\phi^{\mathsf T}L\phi/2$。
交叉项为 $\phi_D^{\mathsf T}(Lh)_D=0$，故能量恰分解为 $\mathcal E(h)+\phi_D^{\mathsf T}L_{DD}\phi_D/2$。平移在 Lebesgue 测度下 Jacobian 为一，再作正交谱分解和 Gaussian 积分，给所述协方差及归一化常数。证毕。

同一配方还表明 $h$ 是在边界固定为 $\eta$ 的所有实高度函数中唯一能量最小者。这个结论没有依赖无限维场的存在；全部矩阵均有限维且非退化。

## 46.2　在随机场中再划一块区域：域 Markov 性质

设 $\Phi_D$ 为零边界 $B$ 下的中心 Gaussian 自由场，即取 $\eta=0$。令非空真子集 $U\subset D$，外部 $W=D\setminus U$。记 $L_{UU},L_{UW}$ 为原图 Laplace 的相应块。$L_{UU}$ 同样正定，因为 $V\setminus U$ 包含非空边界。对给定外部高度 $\Phi_W=y$，定义在 $U$ 的调和函数 $H_U(y)=-L_{UU}^{-1}L_{UW}y$，在 $W$ 上延拓为 $y$、在 $B$ 上延拓为零。

**定理 46.2（域 Markov 分解）。** 将 $\Phi_D$ 写为
$$
 \Phi_D=\widetilde\Phi_U+H,\qquad
 \widetilde\Phi_U|_W=0,\quad
 H|_W=\Phi_W,\quad H|_U=H_U(\Phi_W).
 \tag{46.6}
$$
则 $\widetilde\Phi_U|_U$ 是协方差 $\beta^{-1}L_{UU}^{-1}$ 的中心高斯向量，且与整个外部向量 $\Phi_W$ 独立（从而也与 $H$ 独立）。等价地，给定任意外部高度 $y$，内部的条件律为 $N(H_U(y),\beta^{-1}L_{UU}^{-1})$。

**证明。** 原密度对 $(x_U,x_W)$ 中 $x_U$ 的能量依赖为 $\frac12 x_U^{\mathsf T}L_{UU}x_U+x_U^{\mathsf T}L_{UW}x_W$，其余只含 $x_W$。将 $x_U$ 换成 $z_U+H_U(x_W)$，交叉项消失，密度分成 $e^{-\beta z_U^{\mathsf T}L_{UU}z_U/2}$ 乘一个只依赖 $x_W$ 的非负函数。这个变换的 Jacobian 是分块三角且两个对角块恒等，绝对值一。由于原密度归一，$z_U$ 的因子积分有限且正常数，故联合律分解为归一的两个独立概率。内部因子即所述 Gaussian。通过原变量恢复得到 (46.6)。证毕。

若原本边界 $\eta$ 非零，先减定理46.1 的调和均值，再使用上述分解，也可直接将给定的 $B$ 边界项添入内部调和函数。非零边界仍不改变内部条件协方差。

## 46.3　区域越小，可供内部涨落的自由度越少

记 $G_D=L_{DD}^{-1}$，$G_U=L_{UU}^{-1}$，并将 $G_U$ 在外部 $W$ 上补零得 $\overline G_U$，矩阵尺寸与 $G_D$ 相同。

**定理 46.3（域协方差单调性）。** 若 $U\subset D$，则有半正定矩阵序
$$
 G_D-\overline G_U\succeq0.
 \tag{46.7}
$$
尤其对任意实向量 $b$ 支撑在 $U$ 内，
$b^{\mathsf T}G_D b\ge b_U^{\mathsf T}G_U b_U$，包括各内部点的方差单调性。此外 $U$ 上的精确协方差差为
$$
 (G_D)_{UU}-G_U
   =A(G_D)_{WW}A^{\mathsf T},\qquad
 A=-L_{UU}^{-1}L_{UW}.
 \tag{46.8}
$$

**证明。** 定理46.2 给 $\Phi_D=\widetilde\Phi_U+H$，其中两个中心向量独立。因此 $\operatorname{Cov}(\Phi_D)=\beta^{-1}\overline G_U+\operatorname{Cov}(H)$，乘 $\beta$ 后差为半正定，得到 (46.7)。在 $U$ 上 $H_U=A\Phi_W$，其协方差为 $\beta^{-1}A(G_D)_{WW}A^{\mathsf T}$，故 (46.8)。证毕。

这个结论是二次型序（任何线性观测的方差都不增），不是简单地比较方差各项后就自动得到。对于不同点之间的协方差逐项也有非负性及域单调性，下一章将通过随机游走 Green 核给出另一个直接解释。

**例题 46.4（均匀边权链中的内部桥）。** 取路径顶点 $0,1,\ldots,n$，相邻边权一，固定两端 $X_0=X_n=0$（$n\ge2$）。便有内部三对角矩阵 $L_{DD}$ 对角为 $2$、邻对角为 $-1$。其 Green 矩阵为
$$
 G_D(i,j)=\frac{\min(i,j)\,[n-\max(i,j)]}{n},\qquad
                    1\le i,j\le n-1 .
 \tag{46.9}
$$
核对方式为固定 $j$：右侧在 $i\le j$、$i\ge j$ 各自线性，边界为零，负离散二阶差分只在 $i=j$ 处等于一，所以该列是 $L_{DD}^{-1}$ 的第 $j$ 列。

给定两个内部点 $a<b$ 的高度，把其间 $a<i<b$ 的顶点取为 $U$，调和延拓为两端值的线性插值；随机剩余的 Green 核为 (46.9) 中长度换成 $b-a$、坐标平移减 $a$ 的相应式子。于是中间的高度像离散 Brownian bridge，且条件协方差的下降恰来自去除边界高度不确定性。

## 习题

<div data-mb-exercise="ch46-ex01">

**练习 46.1。** 对三顶点路径 $0-1-2$、两条边权分别 $a,b>0$，固定 $X_0=\eta_0,X_2=\eta_2$。求内部随机高度 $X_1$ 的均值、方差及最小边界延拓能量。

</div>

<div data-mb-exercise="ch46-ex02">

**练习 46.2。** 在例题46.4 中 $n=4$，计算 $X_2$ 的无条件方差；再条件于 $X_1,X_3$，求 $X_2$ 的条件平均、条件方差，并核对方差单调。

</div>

<div data-mb-exercise="ch46-ex03">

**练习 46.3。** 对例题46.4，计算 $G_D(i,j)$ 在 $i=j$ 处的负二阶差分，直接验证 (46.9) 中的系数。

</div>

<div data-mb-exercise="ch46-ex04">

**练习 46.4。** 对定理46.2 中的 $\widetilde\Phi_U$ 与 $\Phi_W$，直接计算任意两线性观测的交叉协方差为零，并说明这里为什么也能得到独立性。

</div>

<div data-mb-exercise="ch46-ex05">

**练习 46.5。** 给定非空 $U\subset D$，用二次变分公式
$b^{\mathsf T}L_{DD}^{-1}b=\max_z(2b^{\mathsf T}z-z^{\mathsf T}L_{DD}z)$
（先证明它）再给出 (46.7) 的矩阵序证明。

</div>
