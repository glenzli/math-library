# 第八章　把反馈的真状态换成估计，稳定性还在吗

调节温度的反馈律若能读到每只水箱，就可以按第六章假设用真状态算输入。但估计值用的是历史读数，而且它会被我们刚算出的输入重新影响；两个各自能收敛的算法放在一起，不总能凭直觉断定仍会收敛。线性观测器有一个特别有用的结构：用估计误差作坐标后，误差会推动真状态，真状态却不再回到误差方程。这样才有权把两部分的稳定性分开检查，也看得见误差在暂态里是怎样传给物理状态的。

## 8.1 两条闭环的特征值可以分开检查

保持 $\dot x=Ax+Bu,\ y=Cx$。若有真状态，令反馈为 $u=-Kx$。只量输出时，使用第七章的观测方程，并把反馈改为 $u=-K\widehat x$；观测器使用的输入是系统实际收到的同一个 $u$。令 $e=x-\widehat x,\ F_c=A-BK,\ F_o=A-LC$。

**定理 8.1（观测反馈的分离原理）。** 在上述同模型、无噪声设定下，闭环全状态 $(x,\widehat x)$ 对所有初值指数趋零，当且仅当 $F_c,F_o$ 都是 Hurwitz。

**证明。** 由 $u=-K(x-e)$ 得 $\dot x=F_c x+BK e$。观测器和系统的已知输入项并行抵消，仍有 $\dot e=F_o e$。因此
$$
\frac d{dt}\begin{pmatrix}x\\e\end{pmatrix}
=\begin{pmatrix} F_c&BK\\0&F_o\end{pmatrix}
\begin{pmatrix}x\\e\end{pmatrix}. \tag{8.1}
$$
变换 $(x,\widehat x)\mapsto(x,e)$ 可逆且线性，原闭环具有这个矩阵的特征值（含代数重数）。上三角分块的特征多项式是两个对角块的特征多项式之积，所以可分别检查两块是否 Hurwitz，再应用第四章命题 4.1。这里“分离”指稳定性检验和增益可行性，不等于两块的轨迹彼此没有影响，也不保证用估计替代后仍达到全状态问题的最优代价。

## 8.2 相同的指数率仍可能留下一个 $t$ 因子

**命题 8.2（估计误差推给真状态的暂态）。** 若
$\|e^{t F_c}\|\le M_c e^{-\alpha_c t},\ \|e^{t F_o}\|\le M_o e^{-\alpha_o t}$，则
$$
\|x(t)\|\le M_c e^{-\alpha_c t}\|x(0)\|+
M_c M_o\|BK\|\,\|e(0)\|
\begin{cases}
\dfrac{e^{-\alpha_o t}-e^{-\alpha_c t}}{\alpha_c-\alpha_o},&\alpha_c\ne\alpha_o,\\[4pt]
t e^{-\alpha_c t},&\alpha_c=\alpha_o.
\end{cases} \tag{8.2}
$$

**证明。** 用常系数变参数公式，
$x(t)=e^{tF_c}x(0)+\int_0^t e^{(t-s)F_c}BK e^{sF_o}e(0)\,ds$。
对积分取范数并逐项代入矩阵指数估计，剩下的 $\int_0^t e^{-\alpha_c(t-s)-\alpha_o s}ds$ 直接化为（8.2）两个分支。分母可能为负，而此时分子也为负，因此积分因子始终非负。当两率相等时，$t e^{-\alpha_c t}$ 不能用固定常数乘同一个 $e^{-\alpha_ct}$ 上界，但可用任意严格较小正指数的衰减上界。它不是势能不再衰减，而是耦合暂态。

**例题 8.3（热模型的同率估计）。** 取标量 $A=1,B=C=1$ 作为外部作用下的线性温差模型，$K=L=2$。则 $F_c=F_o=-1$。式（8.1）直接解得 $e(t)=e(0)e^{-t}$、$x(t)=e^{-t}[x(0)+2t e(0)]$。若只用两个孤立子系统的 $e^{-t}$ 因子，不会看到估计误差连续进入真状态累积出的 $t$ 因子。

## 8.3 复合能量与测量偏差是两个不同的问题

**命题 8.4（一个复合 Lyapunov 证书）。** 若 $F_c,F_o$ 都 Hurwitz，取第四章的正定解 $P_c,P_o$ 满足 $F_c^{\mathsf T}P_c+P_cF_c=-I$、$F_o^{\mathsf T}P_o+P_o F_o=-I$。当 $\gamma>2\|P_c BK\|^2$ 时，
$V=x^{\mathsf T}P_cx+\gamma e^{\mathsf T}P_o e$ 正定，且沿无噪声闭环有
$$
\dot V\le-\tfrac12\|x\|^2-(\gamma-2\|P_cBK\|^2)\|e\|^2. \tag{8.3}
$$

**证明。** 直接用（8.1）求导，得到
$-\|x\|^2-\gamma\|e\|^2+2x^{\mathsf T}P_cBK e$。交叉项由 $2ab\le \tfrac12 a^2+2b^2$ 上界为 $\tfrac12\|x\|^2+2\|P_cBK\|^2\|e\|^2$。合并即可。由于 $V$ 与 $\|x\|^2+\|e\|^2$ 等价，该证书也直接给指数衰减。

若读数实际是 $y=Cx+d(t)$，保持其他模型不变，误差方程变为 $\dot e=F_o e-Ld(t)$。对有界的偏差，变参数公式给
$$
\|e(t)\|\le M_o e^{-\alpha_o t}\|e(0)\|+
\frac{M_o\|L\|}{\alpha_o}(1-e^{-\alpha_o t})\|d\|_\infty .
$$
因此分离原理的无噪声结论不能直接说成有常值仪表偏移时估计仍收敛到真值。常值 $d$ 下，稳定误差方程的极限是 $F_o^{-1}Ld$，一般不为零。增大观测器的理论衰减率也不等于让偏差消失。

### 延伸阅读

[MIT 6.011 第 6 章](https://ocw.mit.edu/courses/6-011-introduction-to-communication-control-and-signal-processing-spring-2010/205766623e6e6edc42f9b6d129f18d30_MIT6_011S10_chap06.pdf) 给出线性观测反馈的背景。这里的结论依赖常系数、线性、共享已知输入及观测模型正确；并未证明受限输入或非线性闭环也有同样的分离性质。

## 习题

<div data-mb-exercise="ch08-ex01">

**8.1** 取标量 $A=B=C=1,\ K=3,\ L=4$。求 $(x,e)$ 的两个闭环特征值，写出 $x(t),e(t)$ 关于 $x(0),e(0)$ 的显式表达。

</div>

<div data-mb-exercise="ch08-ex02">

**8.2** 在例题 8.3 中取 $x(0)=0,\ e(0)=1$。证明不存在常数 $M$ 使 $|x(t)|\le M e^{-t}$ 对所有 $t\ge0$ 成立；给出对任意 $0<\beta<1$ 的一个 $M_\beta e^{-\beta t}$ 上界。

</div>

<div data-mb-exercise="ch08-ex03">

**8.3** 在 8.1 的系统中，求标量 $P_c,P_o$。给出一个满足（8.3）条件的简单正数 $\gamma$，并写出对应的 $V$ 与 $\dot V$ 的负二次上界。

</div>

<div data-mb-exercise="ch08-ex04">

**8.4** 真实系统收到输入 $u(t)$，但观测器误以为输入是 $\widehat u(t)$，同时读数有偏差 $d(t)$。求误差方程，并在 $F_o$ Hurwitz 时给有界的 $u-\widehat u,d$ 一个误差上界。

</div>

<div data-mb-exercise="ch08-ex05">

**8.5** 仍用 8.1 的标量系统，设读数存在常偏差 $d$，输入模型一致。求 $e,x,u$ 的稳态，说明为何该误差并不与无噪声的分离结论冲突。

</div>
