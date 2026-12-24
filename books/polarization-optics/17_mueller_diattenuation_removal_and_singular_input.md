# 第十七章　从 Mueller 矩阵剥离二向衰减

如果把一束光的偏振方向调一圈，记录到的总亮度可能随方向变。这些亮度读数是 Mueller 矩阵的第一行，却还没告诉我们透出的光偏向哪里。反过来，无偏振光透出后偏向哪边，由第一列决定。两者不必相同。本章从第一行构造一个纯二向衰减片，把它从矩阵右侧剥离；剩余部分不再随输入方向改变总强度。

## 17.1 首行是一个二阶正算子

用[第五章](05_jones_mueller_and_diattenuation.md)的厄米基 $B_0=I_2,B_1,B_2,B_3$，相干矩阵写作 $J=(S_0 I_2+\sum_{j=1}^3 S_j B_j)/2$。物理输入满足 $J\ge0$；这等价于 $S_0\ge \lVert\boldsymbol S\rVert$，其中 $\boldsymbol S=(S_1,S_2,S_3)^{\mathsf T}$。本章只处理已知可由 Jones 分支和实现的实 Mueller 矩阵，亦即
$$
\Phi(J)=\sum_a K_a J K_a^\dagger .
$$
分支权重已吸收到 $K_a$ 中。若要从数据先判定这一假设，可用[第十一章](11_jones_mixture_covariance_and_branch_rank.md)的半正定协方差判据。

**命题 17.1（首行与强度算子）。** 设 Mueller 矩阵为 $M$，$\mu=M_{00}$。若 $\Phi$ 非零，则 $\mu>0$，可写
$$
\widetilde M=\mu^{-1}M=\begin{pmatrix}1&d^{\mathsf T}\\p&m\end{pmatrix}.
$$
这里 $d,p$ 为三维实列向量，$m$ 为实 $3\times3$ 矩阵。$d$ 称为二向衰减向量，$p$ 是单位强度无偏振输入在归一化矩阵下产生的偏振向量。强度算子满足
$$
\sum_a K_a^\dagger K_a=\mu\Bigl(I_2+\sum_{j=1}^3 d_j B_j\Bigr).
\tag{17.1}
$$
必有 $\lVert d\rVert\le1$；$M$ 对所有物理输入都不增光当且仅当 $\mu(1+\lVert d\rVert)\le1$。

**证明。** 记左端为 $G$。由迹的循环性，输出强度是 $\operatorname{tr}(GJ)$，而 Mueller 第一行也给出同一个线性泛函。由于 $\operatorname{tr}(B_iB_j)=2\delta_{ij}$，以 $I_2/2,B_1/2,B_2/2,B_3/2$ 作为厄米空间基即可比较系数。$\mu=\operatorname{tr}G/2$；若它是零，正半定的 $G$ 为零，从而 $\sum_a\lVert K_a v\rVert^2=0$ 对所有 $v$，每个分支都为零。若 $\mu>0$，按第一行得到（17.1）。

三矩阵 $B_j$ 平方为 $I_2$，对不同下标反交换，所以 $(\sum_j d_jB_j)^2=\lVert d\rVert^2I_2$。该矩阵迹为零，它的谱为 $\pm\lVert d\rVert$（零向量时两个特征值均为零）。由 $G\ge0$ 得 $\lVert d\rVert\le1$。总强度不增等价于 $G\le I_2$：必要性可逐个测试纯态 $vv^\dagger$，充分性由 $\operatorname{tr}((I_2-G)J)\ge0$ 得到。因此只要检查最大的特征值 $\mu(1+\lVert d\rVert)$。

## 17.2 构造纯二向衰减片并右消去

令 $\delta=\lVert d\rVert$ 和 $c=\sqrt{1-\delta^2}$。若 $d\ne0$，记 $\widehat d=d/\delta$，令
$$
L_d=cI_3+(1-c)\widehat d\,\widehat d^{\mathsf T};
$$
若 $d=0$，直接令 $L_d=I_3$。因此 $L_d$ 保持 $d$ 方向，横向乘 $c$。

**命题 17.2（二向衰减因子）。** 全部 $\delta\le1$ 上，正半定 Jones 矩阵
$$
H_d=\Bigl(I_2+\sum_j d_jB_j\Bigr)^{1/2}
$$
诱导的 Mueller 矩阵为
$$
D(d)=\begin{pmatrix}1&d^{\mathsf T}\\d&L_d\end{pmatrix}.
\tag{17.2}
$$
若 $\delta<1$，则
$$
D(d)^{-1}=\frac{D(-d)}{1-\delta^2}.
\tag{17.3}
$$

**证明。** 若 $d=0$，$H_d=I_2$。对 $d\ne0$，可先选一个正交 Jones 基，将 $\sum_j d_jB_j$ 写成 $\operatorname{diag}(\delta,-\delta)$。在这个基中使用第五章的差别衰减计算：强轴、弱轴的强度倍率是 $1+\delta,1-\delta$，均值为 $1$，横向因子是二者几何平均 $c$。换回原基，第一 Stokes 轴转回 $\widehat d$，其垂直平面仍作同倍缩放，得（17.2）。这里基变换由幺正共轭给出保正交的 Stokes 作用，亦可用[第九章](09_su2_sphere_rotations_and_synthesis.md)的表示。由于 $L_dd=d$ 且 $L_d^2=c^2I_3+dd^{\mathsf T}$，块乘得 $D(d)D(-d)=c^2I_4$。$c>0$ 时即为（17.3）。

**定理 17.3（剥离后强度恒定）。** 假定 $\Phi\ne0$ 且 $\lVert d\rVert<1$。存在唯一矩阵 $N$ 满足
$$
M=\mu N D(d).
$$
它可由 Jones 分支和实现，且对任何输入都保持总强度。分块写作
$$
N=\begin{pmatrix}1&0\\ p_{\mathrm{res}}&T\end{pmatrix},\qquad
p_{\mathrm{res}}=\frac{p-md}{1-\delta^2},\qquad
T=\frac{(m-pd^{\mathsf T})L_d}{1-\delta^2}.
\tag{17.4}
$$
因而它在归一化 Stokes 球上是仿射作用 $\boldsymbol s\mapsto p_{\mathrm{res}}+T\boldsymbol s$。

**证明。** 由（17.3）只能取 $N=\widetilde M D(d)^{-1}$。$\widetilde M$ 的首行恰为 $D(d)$ 的首行，故 $N$ 首行是 $(1,0,0,0)$，总强度守恒。对其余三行用（17.3）作块乘，并用 $d^{\mathsf T}L_d=d^{\mathsf T}$，得（17.4）。在 Jones 表示上，$D(d)^{-1}$ 是 $J\mapsto H_d^{-1}JH_d^{-1}$ 的 Mueller 矩阵。$N$ 的分支可直接选为 $\mu^{-1/2}K_a H_d^{-1}$；它们的强度算子由（17.1）恰好等于 $I_2$。

逆矩阵用于计算，并不是一片必须实际串进去的无源元件。若原矩阵总强度不增，则可把 $\mu$ 留在最前端的二向衰减因子里：$\mu D(d)$ 的两轴强度倍率为 $\mu(1\pm\delta)$，均不超过 $1$。残余因子保持总强度。这也解释了为什么在矩阵乘积中要从**右侧**去除 $D(d)$：光先经过输入端的二向衰减，后经过剩余部分。

**例 17.4（残余的偏振偏移不是首列）。** 令 $d=(3/5,0,0)^{\mathsf T}$，以及
$$
N=\begin{pmatrix}1&0\\q&\tfrac12 I_3\end{pmatrix},
\qquad q=(0,1/4,0)^{\mathsf T}.
$$
这是合法的分支和：一半保持原态，一半把单位强度态换成偏振向量 $(0,1/2,0)^{\mathsf T}$ 的固定态；后者有第十一章所构造的 Jones 分支。$\widetilde M=N D(d)$ 的首列下块是 $q+\tfrac12 d$，既不等于 $q$，也不等于 $d$。把无偏振透射后的偏移直接当作退偏部分的偏移，会把输入端的强轴效应重复计算。

## 17.3 理想偏振选择时，何处失去辨识性

**命题 17.5（满二向衰减）。** 设 $\mu>0$ 且 $\lVert d\rVert=1$。令 $v$ 为 $G=\sum_a K_a^\dagger K_a$ 非零特征值的单位特征向量。存在固定半正定矩阵 $\rho$，$\operatorname{tr}\rho=1$，使所有输入满足
$$
\Phi(J)=2\mu\, (v^\dagger J v)\,\rho .
\tag{17.5}
$$
因此只要输出非零，其归一化态与输入无关；同时不能由数据唯一读出输入端之后的一个保强度因子。

**证明。** 此时 $G=2\mu vv^\dagger$。对 $w\perp v$，有 $\sum_a\lVert K_a w\rVert^2=w^\dagger G w=0$，所以每个 $K_a$ 都在该正交线消失。令 $u_a=K_a v$，便有 $K_a=u_a v^\dagger$。代回分支和，得到输出是 $v^\dagger Jv$ 乘 $\sum_a u_a u_a^\dagger$。后者迹为 $\sum_a \lVert u_a\rVert^2=v^\dagger Gv=2\mu$，归一化即得（17.5）。

在极端情形取 $\rho=vv^\dagger$，二向衰减片输出只在该投影的一维线上。令 $\Pi=vv^\dagger$，恒等作用以及去掉此基下非对角项的作用 $X\mapsto \Pi X\Pi+(I_2-\Pi)X(I_2-\Pi)$ 都保持总强度，也都在这条线上恒等，但它们作为整个相干空间上的作用并不相同。于是两种不同的后续因子给出完全相同的整体读数。不能把（17.4）取到 $\delta=1$ 来恢复丢掉的通道。

## 习题

<div data-mb-exercise="ch17-ex01">

在第二 Stokes 轴方向取 $d=(0,3/5,0)^{\mathsf T}$，写出 $D(d)$，分别计算它与其逆作用于 $(5,0,-3,0)^{\mathsf T}$ 的结果，并用原矩阵乘回核对。

</div>

<div data-mb-exercise="ch17-ex02">

计算例 17.4 中的 $m$，再从 $\widetilde M$ 的 $d,p,m$ 用（17.4）恢复 $p_{\mathrm{res}},T$，不要直接用给定的 $N$ 作为答案。

</div>

<div data-mb-exercise="ch17-ex03">

一个已通过 Jones 分支判据的 Mueller 矩阵，测到 $\mu=0$。能否仍存在别的输入透出非零光？说明这一结论为何依赖物理可实现假设。

</div>

<div data-mb-exercise="ch17-ex04">

若 $d$ 为第一 Stokes 轴上的单位向量，确定所有无输出的物理输入。计算对两个不同强度、同样能透光的输入，归一化输出 Stokes 向量是否会变。

</div>

<div data-mb-exercise="ch17-ex05">

求 $D(d)$ 在普通欧氏范数下的谱条件数，分别给出 $\delta=0,3/5,99/100$ 的数值。为什么即使因子存在，直接从测量数据剥离它也可能放大误差？

</div>
