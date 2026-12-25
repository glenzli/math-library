# 第四十二章　分数 Fourier 群怎样在位置和频率之间旋转，并保持二阶不确定性面积

上一章把分数 Fourier 变换定义成 Hermite 模态的相位群。随着角度改变，位置算子和频率算子在这个群的共轭作用下按旋转律混合，从而二阶矩构成的 covariance 椭圆也随之旋转。第三十五、三十六章曾从 Wigner 与传播矩研究相空间几何。本章仅在数学上的 Schwartz 函数空间内严格推导算子共轭关系，用它读出二阶矩与对称协方差的变换，并证明二阶不确定性矩阵的行列式下界及其精确 Gaussian 等号条件。这里讨论的是信号函数的数学矩，不引入特定仪器或空间测量系统。

## 42.1　升降算子与位置、频率算子的共轭关系

令 $Qf(x)=xf(x)$、$Pf(x)=-i f'(x)$，在 Schwartz 空间上满足 $[Q,P]=iI$（交换子取 $PQ$ 次序时符号相反）。定义
$$
 A=\frac{Q+iP}{\sqrt2}=\frac{x+\partial_x}{\sqrt2},
 \qquad A^\dagger=\frac{Q-iP}{\sqrt2}.
$$
它们在归一 Hermite 基上满足 $Ah_n=\sqrt n\,h_{n-1}$（$Ah_0=0$）、$A^\dagger h_n=\sqrt{n+1}\,h_{n+1}$。

**定理 42.1（角度旋转的算子恒等式）。** 对 Schwartz 函数，上一章的 $\mathcal U_\alpha$ 满足
$$
 \mathcal U_\alpha^*Q\mathcal U_\alpha=Q\cos\alpha+P\sin\alpha,
 \qquad
 \mathcal U_\alpha^*P\mathcal U_\alpha=-Q\sin\alpha+P\cos\alpha .
 \tag{42.1}
$$

**证明。** 在 Hermite 基向量上利用 (41.1)，
$\mathcal U_\alpha^*A\mathcal U_\alpha h_n=e^{-in\alpha}e^{i(n-1)\alpha}\sqrt n\,h_{n-1}=e^{-i\alpha}Ah_n$，对 $n=0$ 显然；同理 $\mathcal U_\alpha^*A^\dagger\mathcal U_\alpha=e^{i\alpha}A^\dagger$ 于有限线性组合上。又 $Q=(A+A^\dagger)/\sqrt2$、$P=(A-A^\dagger)/(i\sqrt2)$，相加相减即得 (42.1)。

扩展到 Schwartz 函数时，可以对 Hermite 系数截断：$\sum n|\langle h_n,f\rangle|^2<\infty$，因为振子作用在 Schwartz 函数上仍为平方可积，且由分部积分 $\langle h_n,H_{\rm osc}f\rangle=(n+1/2)\langle h_n,f\rangle$。由这条平方可和加权界，有限 Hermite 截断的升降算子像及 $Q,P$ 的像均在 $L^2$ 收敛；乘相位的截断也有同样性质。$\mathcal U_\alpha$ 对 Schwartz 空间封闭：$0<\alpha<\pi$ 时由 (41.4) 的光滑二次相位、缩放和 Fourier 变换构成，其余角度由群与反射延拓。因此在 Schwartz 上 $Q,P$ 可按上述乘法和微分理解。取极限（或使用 $Q,P$ 对 $L^2$ 图范数闭性）即可得公式。证毕。

在 $\alpha=\pi/2$ 时，(42.1) 给通常 Fourier 变换的 $\mathcal F^*Q\mathcal F=P$、$\mathcal F^*P\mathcal F=-Q$。角度零时二者不变，整个族将这两种情形连续连接。

## 42.2　二阶协方差矩阵的旋转

取归一化 Schwartz 函数 $f$（$\|f\|_2=1$），内积约定 $\langle g,h\rangle=\int\bar g h$。令
$$
 q=\langle f,Qf\rangle,\quad p=\langle f,Pf\rangle,\quad
 V_Q=\|(Q-q)f\|_2^2,\quad V_P=\|(P-p)f\|_2^2,\quad
 C=\operatorname{Re}\langle(Q-q)f,(P-p)f\rangle .
 \tag{42.2}
$$
平均 $q,p$ 为实数。定义对称二阶矩矩阵
$$
 \Sigma_f=\begin{pmatrix}V_Q&C\\C&V_P\end{pmatrix}.
$$
对实系数 $(a,b)$，$(a,b)\Sigma_f(a,b)^{\mathsf T}
 =\|[a(Q-q)+b(P-p)]f\|^2\ge0$，所以半正定。

**命题 42.2（二阶矩的旋转律）。** 对 $f_\alpha=\mathcal U_\alpha f$，定义
$R_\alpha=\begin{pmatrix}\cos\alpha&\sin\alpha\\-\sin\alpha&\cos\alpha\end{pmatrix}$。则
$$
 \begin{pmatrix}q_\alpha\\p_\alpha\end{pmatrix}
    =R_\alpha\begin{pmatrix}q\\p\end{pmatrix},\qquad
 \Sigma_{f_\alpha}=R_\alpha\Sigma_f R_\alpha^{\mathsf T}.
 \tag{42.3}
$$
特别地，$\operatorname{tr}\Sigma$、$\det\Sigma$ 和两个本征值均在分数 Fourier 群下不变。

**证明。** 将 $q_\alpha=\langle f,\mathcal U_\alpha^*Q\mathcal U_\alpha f\rangle$，以及频率的相应式，代 (42.1) 即得均值旋转。对中心化算子同样先将 $\mathcal U_\alpha^*$ 左乘作用到 $f_\alpha$ 的变差向量，得到
$(Q-q_\alpha)f_\alpha=\mathcal U_\alpha((Q-q)\cos\alpha+(P-p)\sin\alpha)f$，
$P$ 的对应式亦成立。用酉性保持内积，取实部后得到矩阵乘积式。$R_\alpha$ 正交，所以迹、行列式及谱不变。证毕。

例如位置旋转后的方差
$$
 V_Q(\alpha)=V_Q\cos^2\alpha+V_P\sin^2\alpha+2C\sin\alpha\cos\alpha
             =\tfrac12(V_Q+V_P)+\tfrac12(V_Q-V_P)\cos2\alpha+C\sin2\alpha .
 \tag{42.4}
$$
这就是 $\Sigma_f$ 二次型在单位方向上的值。其最小和最大值分别为矩阵的两个本征值：
$$
 v_\pm=\frac{V_Q+V_P}{2}
       \pm\sqrt{\left(\frac{V_Q-V_P}{2}\right)^2+C^2}.
 \tag{42.5}
$$
若选择某个旋转方向使非对角协方差为零，两个旋转后坐标方差即这两个本征值。若它们相等，则 $\Sigma_f$ 是常数倍单位阵，任意角度的二阶式相同；不意味着整个信号函数的强度在所有角度下都相同。

## 42.3　二阶不确定性的精确行列式界

**定理 42.3（位置—频率协方差的不确定性）。** 对归一化 Schwartz 函数，
$$
 V_QV_P-C^2\ge\frac14 .
 \tag{42.6}
$$
特别地 $\Sigma_f$ 正定，且任意旋转后的二阶矩都满足同一行列式界。等号成立当且仅当 $f$ 具有如下复 Gaussian 形式（除去任意常相位）：
$$
 f(x)=c_0\exp\left(ip(x-q)+
             \frac{i\kappa-\eta}{2}(x-q)^2\right),
 \qquad \kappa\in\mathbb R,\quad\eta>0,
 \tag{42.7}
$$
其中 $|c_0|=(\eta/\pi)^{1/4}$，$q,p$ 是其位置、频率均值。

**证明。** 令 $u=(Q-q)f$、$v=(P-p)f$。因 $Q,P$ 在 Schwartz 上对称，且交换子 $[Q,P]=iI$，
$$
 \langle u,v\rangle-\overline{\langle u,v\rangle}
 =\langle f,[Q,P]f\rangle=i .
$$
故 $\langle u,v\rangle=C+i/2$。由 Cauchy 不等式，$V_Q V_P\ge|\langle u,v\rangle|^2=C^2+1/4$，即 (42.6)。

若等号成立，$V_Q>0$（因为归一 $L^2$ 函数不能仅支撑在一点），所以存在 $\lambda\in\mathbb C$ 使 $v=\lambda u$，其中 $\lambda=(C+i/2)/V_Q$，虚部严格正。该等式为
$-if'(x)-p f(x)=\lambda(x-q)f(x)$，解出
$f(x)=c_0 \exp(ip(x-q)+i\lambda(x-q)^2/2)$。置 $\lambda=\kappa+i\eta$，$\eta>0$，由 Gaussian 归一求 $|c_0|$，得到 (42.7)。反过来，(42.7) 给出均值 $q$（平方模关于 $q$ 对称）及 $p$（直接求导，额外项与 $x-q$ 成正比且均值零），并满足 $v=(\kappa+i\eta)u$，所以 Cauchy 等号成立。证毕。

不确定性面积 $\sqrt{\det\Sigma_f}$ 至少为 $1/2$（此处使用单位化 Fourier 角频率约定）；若改用不同 Fourier 归一化，常数会随 $P$ 的交换子尺度重写。在同一群作用下，(42.3) 保持该面积不变。

## 42.4　例子：二次相位 Gaussian 的矩和主轴

对 (42.7)，直接积分和求导给
$$
 V_Q=\frac1{2\eta},\quad
 V_P=\frac{\eta^2+\kappa^2}{2\eta},\quad
 C=\frac\kappa{2\eta}.
 \tag{42.8}
$$
因为 $v=(\kappa+i\eta)u$，后二式也可直接由第一式得到。其矩阵行列式为 $1/4$，即使 $\kappa$ 非零导致普通乘积 $V_QV_P$ 大于 $1/4$，扣除相关项 $C^2$ 后仍达不确定性等号。

对实无相位 Gaussian $\kappa=0$，$V_Q=1/(2\eta)$、$V_P=\eta/2$，两个方差的角度轨迹由 (42.4) 给出。如果 $\eta=1$，它与 Hermite 地板态只是均值平移、频移后的差别，中心化矩阵在旋转下恒定。相反，对第 $n$ 个 Hermite 函数 $h_n$，由升降算子直接算得 $V_Q=V_P=n+1/2$、$C=0$，所以 $\det\Sigma=(n+1/2)^2$；$n>0$ 时协方差椭圆虽同样不随角度旋转改变，却不饱和不确定性下界，也不是 Gaussian 地板态。这再度区分了矩的旋转对称性与整个函数形态。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 用 Hermite 升降关系直接求 $\mathcal U_\alpha^*A^\dagger\mathcal U_\alpha h_n$，再由 $Q=(A+A^\dagger)/\sqrt2$ 核对 (42.1) 的位置算子公式。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 若某归一函数的协方差矩阵为 $\Sigma=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，求两个主方差及 $\alpha=\pi/4$ 时的旋转后矩阵，核对其行列式。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 对 (42.7) 取 $\eta=2,\kappa=1,q=p=0$，求三个二阶矩和行列式。将 $\kappa$ 改为零后，比较位置方差、频率方差及行列式。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 对任一 $h_n$，由升降算子计算 $V_Q,V_P$，并证明对称协方差 $C=0$，核对它何时达到 (42.6) 等号。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 证明对于任意归一化 Schwartz 函数，旋转后最大和最小位置方差之积至少为 $1/4$；说明达到等号与原函数属于哪一类等价。

</div>
