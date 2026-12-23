# 第十章　用实际残差选 Tikhonov 参数

假设一次测量的总误差至多是 $0.6$。把残差硬拟合到 $0.01$，不是把原信号猜准了，而可能只是解释了噪声。本章把第四章的有限维选参推广到紧算子，先确定残差曲线究竟从哪里开始，再问：只看数据和已知噪声预算，什么时候不仅能收敛，还能赶上事先知道真解光滑度时的幂次？最后，一个只有一个非零真信号方向的例子会解释为什么不能无条件回答「总能」。

## 10.1 残差从噪声底起步

沿用第六章的奇异系统。设 $A:H\to G$ 为 Hilbert 空间之间的紧线性算子，$T=A^*A$，正奇异值为 $s_j>0$，$Au_j=s_jv_j$、$A^*v_j=s_ju_j$，记 $t_j=s_j^2$。输入方向 $u_j$ 张成 $(\ker A)^\perp$，读数方向 $v_j$ 张成 $\overline{\operatorname{ran} A}=(\ker A^*)^\perp$，均取闭线性张成。真实数据 $y=Ax^\dagger$，其中 $x^\dagger\perp\ker A$；读数 $y^\delta$ 满足 $\|y^\delta-y\|\le\delta$。把 $y^\delta$ 在 $\ker A^*$ 上的投影记为 $y_\perp^\delta$。讨论选参时固定 $\delta>0$、$\tau>1$。

**定理 10.1（连续残差曲线与后验选择）。** 对 $\alpha>0$ 令
$$
x_\alpha^\delta=(T+\alpha I)^{-1}A^*y^\delta,\qquad
D_\delta(\alpha)=\|Ax_\alpha^\delta-y^\delta\|.
$$
则
$$
D_\delta(\alpha)^2
=\|y_\perp^\delta\|^2+
  \sum_j\left(\frac{\alpha}{t_j+\alpha}\right)^2
         |\langle y^\delta,v_j\rangle|^2.
$$
它连续且非减；若 $y^\delta-y_\perp^\delta\ne0$，则严格递增。端点极限分别是 $D_\delta(0+)=\|y_\perp^\delta\|\le\delta$ 和 $D_\delta(+\infty)=\|y^\delta\|$。因此当 $\|y^\delta\|>\tau\delta$ 时，有唯一有限正参数满足 $D_\delta(\alpha)=\tau\delta$。当 $\|y^\delta\|\le\tau\delta$ 时取零估计，不必寻找有限正根。

**证明。** 正规方程给出 $\langle x_\alpha^\delta,u_j\rangle=s_j\langle y^\delta,v_j\rangle/(t_j+\alpha)$，且 $x_\alpha^\delta\perp\ker A$。重新读数后，$v_j$ 方向的残差系数等于原读数系数乘 $-\alpha/(t_j+\alpha)$，正交数据分量不能由任何 $Ax$ 产生。Parseval 恒等式给出公式。每个求和项由 $|\langle y^\delta,v_j\rangle|^2$ 控制，而这些上界可求和，所以用受控收敛同时得到连续性及两个端点。每个乘子在 $\alpha>0$ 严格递增；有任意一个非零系数就排除了平段。再因 $y\in\operatorname{ran} A$，$\|y_\perp^\delta\|=\|P_{\ker A^*}(y^\delta-y)\|\le\delta$。介值定理给出唯一性与存在性。若数据范数不超过预算，零估计已合格；即使预算恰等于数据范数，也不能把无穷大的端点误当有限根。

**例 10.2（先扣除不可拟合分量）。** 设 $Ax=(2x,0)$，$y^\delta=(2,3/5)$，$\delta=3/5$、$\tau=5/3$。总预算为 $1$，第二坐标已占用平方残差 $9/25$，所以第一坐标要留下残差 $4/5$，不是 $1-3/5$。由 $2\alpha/(4+\alpha)=4/5$ 得 $\alpha=8/3$，估计 $x_\alpha^\delta=3/5$。

单调性说明，求根只需要给定参数能计算残差，不需要求导。理论上可倍增或减半 $\alpha$ 直到夹住预算，然后二分；无限维是否能高精度算出每次残差，还取决于前向模型和线性求解器。Morozov 原则所指的是用已知噪声界来选参数，不是用残差反向估计噪声。更一般的罚项可参见 [Bonesky 的原论文](https://iopscience.iop.org/article/10.1088/0266-5611/25/1/015015)。

## 10.2 不知道源条件，也能证明一致收敛

以下把选出的估计统一记为 $\widehat x^\delta$，包括零估计。在活动分支，$x_\alpha^\delta$ 是 $J_\alpha(x)=\|Ax-y^\delta\|^2+\alpha\|x\|^2$ 的唯一极小点：正规方程消去一次交叉项，故 $J_\alpha(x_\alpha^\delta+h)-J_\alpha(x_\alpha^\delta)=\|Ah\|^2+\alpha\|h\|^2$。将 $x^\dagger$ 代入比较，得到
$$
\tau^2\delta^2+\alpha\|\widehat x^\delta\|^2
\le \delta^2+\alpha\|x^\dagger\|^2.
$$
于是两分支都满足
$$
\|\widehat x^\delta\|\le\|x^\dagger\|,\qquad
\|A(\widehat x^\delta-x^\dagger)\|\le(\tau+1)\delta.
$$

**定理 10.3（无源条件的范数收敛）。** 固定 $y=Ax^\dagger$ 和 $\tau>1$。对任意满足噪声界的读数族，上述规则在 $\delta\downarrow0$ 时给出 $\widehat x^\delta\to x^\dagger$。

**证明。** 对任一趋零的噪声序列，估计有界，任意子列有弱收敛子子列。弱极限 $x_*$ 满足 $Ax_*=y$，因为 $A$ 有界线性且 $A\widehat x^\delta\to y$；估计属于弱闭的 $(\ker A)^\perp$，故 $x_*=x^\dagger$。在该子子列上，由范数上界和弱收敛，
$$
\|\widehat x^\delta-x^\dagger\|^2
\le 2\|x^\dagger\|^2-2\operatorname{Re}\langle \widehat x^\delta,x^\dagger\rangle
\longrightarrow0.
$$
若原序列不在范数中收敛，就有一条与 $x^\dagger$ 的距离始终有正下界的子列，与此矛盾。这里并未用源条件，也无需先估计 $\alpha$ 和 $\delta$ 的相对大小。

## 10.3 源条件怎样转成后验误差

**定理 10.4（至半阶源条件的幂次）。** 若 $x^\dagger=T^\nu w$ 且 $0<\nu\le1/2$、$\|w\|\le \rho$，则
$$
\|\widehat x^\delta-x^\dagger\|
\le (2\rho)^{1/(2\nu+1)}
      \bigl((\tau+1)\delta\bigr)^{2\nu/(2\nu+1)}.
$$
规则并不读取 $\nu$ 或 $\rho$。

**证明。** 写误差 $e=\widehat x^\delta-x^\dagger$。由 $\|x^\dagger+e\|\le\|x^\dagger\|$，
$$
\|e\|^2 \le -2\operatorname{Re}\langle x^\dagger,e\rangle
       \le 2\rho\|T^\nu e\|.
$$
若 $0<\nu<1/2$，对奇异坐标的平方范数用 Hölder：
$$
\sum_j t_j^{2\nu}|\langle e,u_j\rangle|^2
\le
\left(\sum_j t_j|\langle e,u_j\rangle|^2\right)^{2\nu}
\left(\sum_j |\langle e,u_j\rangle|^2\right)^{1-2\nu}.
$$
于是 $\|T^\nu e\|\le \|Ae\|^{2\nu}\|e\|^{1-2\nu}$；端点 $\nu=1/2$ 由 $\|T^{1/2}e\|=\|Ae\|$ 直接成立。若 $e=0$ 无需估计，否则约去 $\|e\|^{1-2\nu}$ 并使用残差上界，便得到结论。

**例 10.5（真解很光滑，噪声却钻进弱方向）。** 在 $\ell^2(\{0,1,2,\dots\})$ 令 $Ae_j=2^{-j/2}e_j$，$x^\dagger=e_0$。对 $j\ge1$ 取 $\delta_j=2^{-j}$、$y^{\delta_j}=e_0+\delta_j e_j$。此真解满足任意正阶源条件，源向量可一律取 $e_0$。当 $j$ 足够大，规则处在活动分支。两项残差的平方之和给出
$$
\sqrt{\tau^2-1}\,\delta_j\le
\frac{\alpha}{1+\alpha}\le \tau\delta_j.
$$
特别地 $\alpha\le2\tau\delta_j$ 对充分大的 $j$ 成立。估计在第 $j$ 方向的系数为 $\delta_j^{3/2}/(\delta_j+\alpha)$，所以误差至少是 $(1+2\tau)^{-1}\sqrt{\delta_j}$。半阶给出的 $\sqrt\delta$ 已不能仅因真解更光滑便统一改进。这个例子针对标准后验 Tikhonov；不是说所有正则化方法都卡在这个幂次。

## 习题

<div data-mb-exercise="ch10-ex01">

**习题 10.1。** 对 $Ax=(3x,0)$、$y^\delta=(3,1/2)$、$\delta=1/2$、$\tau=\sqrt5$，算出选定的 $\alpha$ 与估计；同时给出最小可达残差。

</div>

<div data-mb-exercise="ch10-ex02">

**习题 10.2。** 写出一个 $y\ne0$ 的二维数据例子，使 $\tau=1$、$\|y^\delta\|>\delta$ 却没有任何正 $\alpha$ 能达到预算 $\delta$。说明失败在哪个端点。

</div>

<div data-mb-exercise="ch10-ex03">

**习题 10.3。** 设 $x^\dagger=A^*v$ 且 $\|v\|\le 4$。若 $\tau=2$，不用谱插值，直接从最小化比较得到 $\|\widehat x^\delta-x^\dagger\|^2\le24\delta$，并说明零估计分支为何也适用。

</div>

<div data-mb-exercise="ch10-ex04">

**习题 10.4。** 若真实数据 $y\ne0$，证明当 $\delta\downarrow0$ 时规则最终总在活动分支，且所选 $\alpha\to0$。应允许读数随 $\delta$ 改变。

</div>

<div data-mb-exercise="ch10-ex05">

**习题 10.5。** 在例 10.5 中，写 $a_j=\alpha/\delta_j$。证明 $a_j\to a>0$，其中 $a$ 是 $a^2+(a/(1+a))^2=\tau^2$ 的唯一非负解；求 $\|\widehat x^{\delta_j}-x^\dagger\|/\sqrt{\delta_j}$ 的极限。

</div>
