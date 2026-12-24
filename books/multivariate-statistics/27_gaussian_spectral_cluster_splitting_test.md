# 第二十七章　谱簇整体很稳，里面的特征值却怎样裂开

在高维读数里，最强的几种变化可能强度相近，而它们和后面的方向之间反倒分得很清楚。这时由这些方向合成的平面容易重建，平面里的第一、第二轴却可能随着噪声换位。本章不试图给每根轴强行贴标签，而是给紧靠在一起的那组特征值一个共同的尺度。这个尺度能判断它们有无可辨认的裂分，同时保留外部投影怎样波动的信息。

## 27.1 块内裂分与跨块旋转用的是不同一阶项

固定维数 $p$，令
$$
\Sigma_0=\begin{pmatrix}\lambda I_r&0\\0&\Lambda\end{pmatrix},
\quad 2\le r<p,\quad \lambda>\lambda_{\max}(\Lambda),\quad \Lambda>0,
$$
取固定对称矩阵 $A$，总体协方差为 $\Sigma_N=\Sigma_0+N^{-1/2}A$。数据是独立中心高斯，仍用已知均值的样本协方差 $S_N$。在 $\Sigma_0$ 的正交特征基中，令 $P_0$ 为前 $r$ 维投影。记 $H_N=\sqrt N(S_N-\Sigma_0)$；由高斯中央极限定理有 $H_N\Rightarrow A+G$。若 $\ell_i$ 是 $\Sigma_0$ 的各条特征值，则 $G$ 的上三角坐标独立，非对角方差 $\ell_i\ell_j$，对角方差 $2\ell_i^2$。尤其 $G_{11}=\lambda U_r$，其中 $U_r$ 的独立上三角在对角方差二、非对角方差一。

**命题 27.1（谱簇的局部裂分与整体投影）。** 令 $\widehat P$ 投影到样本前 $r$ 个方向。前 $r$ 个 $\sqrt N(\widehat\lambda_i-\lambda)$ 的有序向量，趋于 $A_{11}+\lambda U_r$ 的有序特征值。同时
$$
\sqrt N(\widehat P-P_0)\Rightarrow
\begin{pmatrix}0&K^\top\\K&0\end{pmatrix},\qquad
K=(\lambda I-\Lambda)^{-1}(A_{21}+G_{21}).
$$
这两组极限相互独立：第一组只用高斯的第一对角块，第二组只用跨块坐标。

**证明。** 写 $\varepsilon=N^{-1/2}$，令反对称矩阵 $J_N$ 的下左块为 $(\lambda I-\Lambda)^{-1}(H_N)_{21}$、上右块为它的负转置、对角块为零。因间隔固定且 $H_N=O_p(1)$，$J_N$ 也有界于概率意义下。将 $S_N$ 用正交矩阵 $e^{\varepsilon J_N}$ 作共轭：
$$
e^{-\varepsilon J_N}S_N e^{\varepsilon J_N}
 =\Sigma_0+\varepsilon[H_N+\Sigma_0J_N-J_N\Sigma_0]+O_p(\varepsilon^2).
$$
交换项正好抵消跨块的一阶项，两个对角块的一阶项不改。Weyl 特征值界于是说明前 $r$ 个根与上方块 $\lambda I_r+\varepsilon(H_N)_{11}$ 的根相差 $O_p(\varepsilon^2)$，因为下方块仍有固定外间隔。对旋转后的整簇投影，[第十二章的投影扰动界](12_principal_subspace_perturbation.md)同样给 $P_0+O_p(\varepsilon^2)$。旋回原坐标就得到
$\widehat P=P_0+\varepsilon(J_NP_0-P_0J_N)+O_p(\varepsilon^2)$，交换子正是显示的块结构。最后用 $H_N$ 的联合极限及高斯块独立即得。 $\square$

整体投影有正则的一阶近似，与第十三章一致；内部若在 $N^{-1/2}$ 尺度才分开，按顺序报的根已经不是各自正态，而要先取一整个随机对称矩阵的特征值。以下检验将这个随机裂分本身当作观测对象。

## 27.2 不选首轴，直接检验内部是否等强

记 $\bar\lambda_N=r^{-1}\sum_{j=1}^r\widehat\lambda_j$。令 $\Pi_{\rm tf}M=M-r^{-1}\operatorname{tr}(M)I_r$ 表示取对称矩阵的迹零部分。

**定理 27.2（簇内等强检验的局部极限）。** 在上述模型下，
$$
T_N=\frac{N}{2\bar\lambda_N^2}\sum_{i=1}^r(\widehat\lambda_i-\bar\lambda_N)^2
\quad\Rightarrow\quad
\chi^2_{\nu}(\omega),\qquad
\nu=r(r+1)/2-1,\quad
\omega=\frac{\|\Pi_{\rm tf} A_{11}\|_F^2}{2\lambda^2}.
$$
在真谱簇等强时可取 $A=0$，极限是中心卡方。局部扰动若只改共同强度，$\omega$ 仍为零。

**证明。** 由上一命题及 $\bar\lambda_N\to_p\lambda$，极限统计量是 $\|\Pi_{\rm tf}(A_{11}+\lambda U_r)\|_F^2/(2\lambda^2)$，因为从所有根扣同一个均值，平方和正好等于对应的迹零矩阵的 Frobenius 范数平方。在 $\mathrm{Sym}_r$ 的标准正交基里（非对角元取 $(E_{ij}+E_{ji})/\sqrt2$），$U_r$ 的系数都是独立方差二的正态。正交投影到迹零子空间后，选任一标准正交基仍是 $\nu$ 个独立方差二的高斯，加上确定的迹零信号。于是归一后正是非中心卡方，非中心参数是其确定移位的长度平方。 $\square$

对簇中心本身，$\sqrt N(\bar\lambda_N-\lambda)$ 的极限是均值 $\operatorname{tr}(A_{11})/r$、方差 $2\lambda^2/r$ 的正态，且与裂分统计量的极限独立：高斯的迹方向和迹零方向相互垂直。整体投影、共同强度和内部裂分，分别来自三个不同方向的误差。经典的固定维重根渐近见 [Anderson 的原论文](https://doi.org/10.1214/aoms/1177704248)。这里的卡方检验假设高斯采样、固定簇维数、固定外间隔；对外间隔也消失或高维噪声连成谱带的情形，不能套用此自由度。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 对 $p=3,r=2$、$\lambda=2,\Lambda=(1)$、$A=0$，求 $N\|\widehat P-P_0\|_F^2$ 的极限分布、簇中心的根号样本量极限方差，以及裂分检验自由度。

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 暂不抽样，考察 $\Sigma_0=\operatorname{diag}(3,3,1)$ 的确定扰动 $\Sigma_0+\varepsilon A$，其中 $A_{31}=A_{13}=3$、其余项为零。求首二根的一阶变化与整簇投影的一阶变化。两者为何不同？

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 若 $r=3$ 且局部块 $A_{11}=\operatorname{diag}(a,-a,0)$，求裂分检验的自由度和非中心参数。把三个根都再加相同漂移会改变它吗？

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 对 $r=2$，不用一般的对称矩阵空间说法，直接用两个对角元的和、差及非对角元，证明簇中心与样本间隔的极限独立。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5。** 若真实协方差固定，外间隔为正，而前 $r$ 根中有两根真的不相等，证明用 27.2 的固定卡方临界值的裂分检验一致。这个结论与 $N^{-1/2}$ 局部替代下的非平凡极限功效矛盾吗？

</div>
