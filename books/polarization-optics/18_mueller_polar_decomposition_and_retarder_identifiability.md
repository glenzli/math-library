# 第十八章　退偏与相位延迟的带符号极分解

上一章从输入端剥掉了依偏振而变的透光率。余下的操作仍然可能把偏振方向转开，同时把球面压成椭球。如何在没有拆开样品的情况下给出一个等价顺序？一种约定是：先用无损延迟器做正交旋转，再由对称的空间块改变各方向的长度。这里的“对称”不总等于“正定”，而某些方向已经被压没时，甚至不能唯一恢复旋转。

## 18.1 状态球的中心与线性块

**命题 18.1。** 设 $N$ 是[第十七章](17_mueller_diattenuation_removal_and_singular_input.md)剥离后的保强度矩阵，或任一首行为 $(1,0,0,0)$ 的 Jones 分支和。写其状态球作用为 $\boldsymbol s\mapsto q+T\boldsymbol s$。则
$$
\lVert q\rVert^2+\lVert T u\rVert^2\le1
\quad\text{对每个 }\lVert u\rVert=1,
\qquad
\lVert T\rVert_{\mathrm{op}}\le\sqrt{1-\lVert q\rVert^2}.
\tag{18.1}
$$

**证明。** 因分支和保持正半定相干矩阵，单位球中的两个输入 $\pm u$ 给出 $\lVert q+Tu\rVert\le1$ 和 $\lVert q-Tu\rVert\le1$。平方后求平均，交叉项消失，得到第一式；对单位 $u$ 取上确界即为第二式。

因此在球心被推离原点时，线性块的伸长上界更严格。但（18.1）不是 Jones 分支可实现的充分条件；第十一章的转置反例满足球内限制，却没有相应分支和。

## 18.2 何时必须给对称块带上负号

**定理 18.2（带符号的左极分解）。** 对任意实三阶矩阵 $T$，可写
$$
T=P R,\qquad R\in SO(3).
\tag{18.2}
$$
约定如下：

- $T$ 可逆时，令 $\varepsilon=\operatorname{sign}(\det T)$，取 $P=\varepsilon(TT^{\mathsf T})^{1/2}$。该约定下 $P,R$ 唯一；$\det T<0$ 时 $P$ 为负定。
- $T$ 奇异时，取 $P=(TT^{\mathsf T})^{1/2}$。可选取 $R$ 为保取向正交变换。当 $\operatorname{rank}T=2$ 时 $R$ 唯一；当秩为 $1$ 或 $0$ 时 $R$ 不唯一。

**证明。** 可逆时令 $R=P^{-1}T$，由 $P^2=TT^{\mathsf T}$ 与 $P=P^{\mathsf T}$ 得 $RR^{\mathsf T}=I_3$。同时正定平方根行列式是 $|\det T|$，故 $\det P=\varepsilon^3|\det T|=\det T$，进而 $\det R=1$。$P$ 由约定确定，$R$ 被等式确定。

奇异时取实奇异值分解 $T=U\Lambda V^{\mathsf T}$，其中 $\Lambda$ 非负对角，至少一个对角元为零。若 $UV^{\mathsf T}$ 的行列式为负，翻转 $U$ 对应一个零奇异值的列；这不改变 $T$，也不改变 $U\Lambda U^{\mathsf T}=(TT^{\mathsf T})^{1/2}$。现取 $R=UV^{\mathsf T}$ 得到（18.2），并且 $\det R=1$。

若 $P R_1=P R_2$，令 $Q=R_1R_2^{\mathsf T}$，则 $P Q=P$，所以 $Q^{\mathsf T}P=P$。即 $Q^{\mathsf T}$ 逐点固定 $P$ 的像。秩为二时这是一整个二维平面；一个保取向正交变换固定该平面两个正交单位方向，也固定它们的叉积，故 $Q=I_3$。秩为一时，绕 $\operatorname{im}P$ 旋转的任意 $Q$ 都满足 $P Q=P$，所以 $Q R_2$ 产生不同解。秩为零时 $P=T=0$，任何旋转都符合（18.2）。

负号约定是为了把相位延迟单独交给真正的偏振球旋转。如果 $T$ 可逆且 $\det T<0$，坚持用正定 $P$ 会迫使 $\det R=-1$。反射属于正交群，却不是幺正 Jones 延迟器在 Stokes 球上的作用。

## 18.3 分解得到的残余仍有合法 Jones 分支

**定理 18.3（输入二向衰减、延迟、退偏）。** 假定 $M$ 满足第十七章的 Jones 分支条件，$M\ne0$，且输入二向衰减向量满足 $\lVert d\rVert<1$。从 $N=\mu^{-1}M D(d)^{-1}$ 读出球的偏移 $q=p_{\mathrm{res}}$ 与线性块 $T$，按定理 18.2 得 $P,R$。令
$$
M_{\mathrm{ret}}=\begin{pmatrix}1&0\\0&R\end{pmatrix},
\qquad
M_{\mathrm{dep}}=\begin{pmatrix}1&0\\q&P\end{pmatrix}.
$$
则有
$$
M=M_{\mathrm{dep}}M_{\mathrm{ret}}\,\bigl(\mu D(d)\bigr).
\tag{18.3}
$$
$M_{\mathrm{ret}}$ 由单个无损 Jones 矩阵实现；$M_{\mathrm{dep}}$ 仍可由 Jones 分支和实现且保持总强度。

**证明。** 由[第九章](09_su2_sphere_rotations_and_synthesis.md)的双覆盖定理，$R$ 有幺正 Jones 代表，且其逆矩阵的代表也是幺正。直接相乘得
$$
M_{\mathrm{dep}}M_{\mathrm{ret}}=\begin{pmatrix}1&0\\q&PR\end{pmatrix}=N.
$$
另一方面 $M_{\mathrm{dep}}=N M_{\mathrm{ret}}^{-1}$，在 Jones 空间只需将 $N$ 的每个分支右乘同一个逆延迟 Jones 矩阵。这样得到的仍是 Jones 分支和，且两个组成作用都保持总强度。再乘回 $\mu D(d)$ 得（18.3）。

因子名称描述的是等价矩阵的作用，不表示器件一定由三层组成，也不表示 $M_{\mathrm{dep}}$ 必须让每个输入的偏振度减小：若 $q\ne0$，原本无偏振的输入还会变成偏振态。交换因子的顺序一般会把 $q$ 也旋转掉。这个乘积的光学背景可参见 [Lu 与 Chipman 的原始论文](https://doi.org/10.1364/JOSAA.13.001106)。

**例 18.4（真的会有负定对称块）。** 各以概率 $1/3$ 应用绕三个坐标轴的半周转动。三个旋转分别在本轴上取 $+1$，在另外两轴取 $-1$；平均后 $q=0,T=-I_3/3$。这是无损延迟器的非相干混合，却有 $\det T<0$。按定理取 $P=-I_3/3,R=I_3$：均匀缩短同时反向已经全部位于对称因子，不能用真正的三维延迟器实现整体反向。

**例 18.5（遗漏了轴，未必遗漏了整个旋转）。** 若 $P$ 的像是二维平面，虽然一个方向无信号，但已有的两个正交方向连同保取向条件决定第三个。若 $P$ 的像只是一条线，绕该线的一个连续转角无法从整体矩阵识别。前一章的 $\lVert d\rVert=1$ 是另一种缺失：那里在刚读入光时就只留下一个强度读数，还不能唯一构造本章的 $N$。

## 习题

<div data-mb-exercise="ch18-ex01">

保强度 Mueller 矩阵的 $q=0$，线性块为
$$
T=\begin{pmatrix}0&-1/2&0\\1/2&0&0\\0&0&1/4\end{pmatrix}.
$$
求 $P,R$，写出延迟因子的旋转轴和角度，并给出一个由三个坐标轴的半周转动及恒等作用组成的 $P$ 的实现。

</div>

<div data-mb-exercise="ch18-ex02">

将绕第一、第二、第三轴的三个半周转动按 $2/5,7/20,1/4$ 混合，求 $T,P,R$。证明没有正定 $P$ 和 $SO(3)$ 中的 $R$ 能给出同一个 $T$。

</div>

<div data-mb-exercise="ch18-ex03">

令 $T=\begin{pmatrix}0&1/2&0\\1/2&0&0\\0&0&0\end{pmatrix}$。给出定理 18.2 的 $P$ 与唯一保取向 $R$，说明第三方向的符号不由直接测得的第三列给出。

</div>

<div data-mb-exercise="ch18-ex04">

对于令 $q=0$、$T=\operatorname{diag}(0,0,1)$ 的完全去相干作用，写出一整族相容的延迟矩阵 $R$，并证明它们给出相同的 $P R$。

</div>

<div data-mb-exercise="ch18-ex05">

令 $q=e_1/4$、$T=R/2$，其中 $R$ 绕第三轴右手转 $\pi/2$。用原态和固定态的混合验证这是合法的保强度球作用，再比较 $M_{\mathrm{dep}}M_{\mathrm{ret}}$ 与 $M_{\mathrm{ret}}M_{\mathrm{dep}}$ 对无偏振输入的结果。

</div>
