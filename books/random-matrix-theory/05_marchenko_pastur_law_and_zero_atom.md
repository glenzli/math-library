# 第五章　Marchenko–Pastur 律：连续谱旁为什么还留着零点的质量

设每个样本只有 $n$ 份，却要估计 $p_n$ 个方向的方差。若 $p_n>n$，样本所张成的空间最多有 $n$ 维，至少有 $p_n-n$ 个方向的样本方差恰好为零。其余方向并没有都堆在一附近。上一章的树数已经确定了极限的各阶矩，现在要把这些数字还原成一张谱图：它有一段连续密度，有时在零点还有一个真正的原子。我们将把连续部分和零点质量分别算出，而不把大量近零特征值和恰好为零的方向混为一谈。

## 5.1　从平移缩放后的半圆构造候选密度

固定长宽比 $\gamma>0$，令

$$
a_\gamma=(1-\sqrt{\gamma})^2,\qquad
b_\gamma=(1+\sqrt{\gamma})^2,\qquad
c_\gamma=1+\gamma.
$$

定义

$$
w_\gamma(x)=\frac{\sqrt{(b_\gamma-x)(x-a_\gamma)}}{2\pi\gamma}
\mathbf 1_{\{a_\gamma<x<b_\gamma\}} .
\tag{5.1}
$$

这是第二章的标准半圆经 $v\mapsto c_\gamma+\sqrt{\gamma}\,v$ 后的概率密度。协方差候选谱不是 $w_\gamma$ 本身，而是在正轴取 $w_\gamma(x)/x$。与其预先假定这个除法不改变质量，不如先算出留下了多少。

记 $I_\gamma(z)=\int w_\gamma(x)/(z-x)\,dx$。由引理 3.5 和变量换元，对于实数 $z>b_\gamma$，

$$
I_\gamma(z)=\frac{z-c_\gamma-\sqrt{(z-a_\gamma)(z-b_\gamma)}}{2\gamma},
\tag{5.2}
$$

此处根号取正值。若 $z<a_\gamma$，利用 $w_\gamma$ 关于 $c_\gamma$ 的对称性，有 $I_\gamma(z)=-I_\gamma(2c_\gamma-z)$，故 (5.2) 中的根号应改成**加号**。让负数 $z$ 递增到零，由单调收敛，

$$
\int_0^\infty \frac{w_\gamma(x)}{x}\,dx
=-I_\gamma(0-)
=\frac{1+\gamma-|1-\gamma|}{2\gamma}
=\min(1,\gamma^{-1}).
\tag{5.3}
$$

即使 $\gamma=1$，候选密度在零附近无界，式 (5.3) 仍证明了它可积。这时 $a_\gamma=0$，没有一块缺失的质量要补。若 $\gamma>1$，连续部分只占 $1/\gamma$，必须把剩余质量单独保留下来。

**定义 5.1（Marchenko–Pastur 分布）。** 记 $(s)_+=\max(s,0)$，令

$$
\mu_\gamma
=(1-\gamma^{-1})_+\,\delta_0+
   \frac{w_\gamma(x)}{x}\,dx\quad(x>0\text{ 上取连续密度}).
\tag{5.4}
$$

$\delta_0$ 为零点的单位点质量。由 (5.3)，这不是事后再归一化的写法，而是总质量恰为一的概率测度。它的连续部分总在 $[a_\gamma,b_\gamma]$；$\gamma>1$ 时零点是与这段区间分开的原子。

## 5.2　候选谱的矩恰好是树数

**命题 5.2（柯西变换及矩）。** 用第三章的符号约定 $G_\gamma(z)=\int(z-x)^{-1}\,d\mu_\gamma(x)$。对实 $z>b_\gamma$，

$$
G_\gamma(z)=\frac{z+\gamma-1-\sqrt{(z-a_\gamma)(z-b_\gamma)}}{2\gamma z}.
\tag{5.5}
$$

而且 $\int x^k\,d\mu_\gamma(x)=M_k(\gamma)$，其中 $M_k$ 由 (4.6) 给出，$k=0$ 也成立。

**证明。** 将 $1/(x(z-x))$ 写成 $z^{-1}(1/x+1/(z-x))$。零点原子的权与 $\int w_\gamma/x$ 之和为一，所以
$$
G_\gamma(z)=z^{-1}\bigl(1+I_\gamma(z)\bigr).
\tag{5.6}
$$
代入 (5.2) 给出 (5.5)。又 (5.2) 满足 $\gamma I_\gamma(z)^2-(z-c_\gamma)I_\gamma(z)+1=0$。换成 $G_\gamma$ 化简得
$$
\gamma zG_\gamma(z)^2-(z+\gamma-1)G_\gamma(z)+1=0.
\tag{5.7}
$$
令 $t=1/z$，$R_*(t)=zG_\gamma(z)=\int(1-tx)^{-1}\,d\mu_\gamma(x)$。当 $|t|<1/b_\gamma$，几何级数可逐项积分，$R_*(t)$ 就是矩的生成函数。式 (5.7) 改写为 $R_*-1=t R_*(1+\gamma(R_*-1))$，即 (4.5) 中 $U=R_*-1$ 的同一个方程。对常数项为零的 $U$，右边带一个 $t$，逐级确定所有系数，所以解唯一。故 $R_*$ 的矩系数与上章的 $R$ 相同。证毕。

**如何读根号。** 在复平面去掉 $[a_\gamma,b_\gamma]$ 后，$I_\gamma(z)$ 由积分定义，且解析。令 $D_\gamma(z)=z-c_\gamma-2\gamma I_\gamma(z)$，则
$D_\gamma(z)^2=(z-a_\gamma)(z-b_\gamma)$：双方解析，在实 $z>b_\gamma$ 一致，因此在整个连通域一致。这样定义的平方根在大 $z$ 处满足 $D_\gamma(z)/z\to1$；它在实轴右侧为正、左侧为负。用这个 $D_\gamma$ 代入 (5.5)，就得到不靠临时选择正负号的复变换。式 (5.6) 适用于这里的 $z\ne0$。不能在左侧把两个负因子的积直接开成正平方根，再塞进整个公式。

这种变换既区分符号也区分质量。对 $\eta>0$，

$$
-\frac{1}{\pi}\operatorname{Im}G_\gamma(x+\mathrm{i}\eta)
=\int\frac{\eta}{\pi((x-y)^2+\eta^2)}\,d\mu_\gamma(y).
\tag{5.8}
$$

在左边与连续紧支撑函数 $f$ 作积分配对，右边应用 Fubini 并令 $x=y+\eta u$。内层积分由 $\|f\|_\infty/(\pi(1+u^2))$ 控制，趋于 $f(y)$，故这些平滑密度在上述检验函数下恢复原测度。若只想看零点，$\mathrm{i}\eta/(\mathrm{i}\eta-y)$ 的模不超过一，逐点趋于 $\mathbf 1_{\{y=0\}}$，因而

$$
\lim_{\eta\downarrow0}\mathrm{i}\eta G_\gamma(\mathrm{i}\eta)=\mu_\gamma(\{0\}) .
\tag{5.9}
$$

零点附近密度很高，和在零点恰有一个正质量，是 (5.8) 与 (5.9) 能分清的两件事。

## 5.3　样本协方差的整体谱收敛

**定理 5.3（Marchenko–Pastur 律）。** 在第四章 (4.1) 的条件下，经验谱测度 $\mu_{S_n}$ 几乎必然弱收敛到 $\mu_\gamma$。这里的证明使用统一的各阶矩界，不宣称这些条件是必要的。

**证明。** 在定理 4.4 同时给出全部矩极限的概率一事件上固定一个样本，记其经验谱测度为 $\mu_n$。命题 5.2 已识别各阶矩。给定 $L>b_\gamma$ 和非负整数 $d$，任取整数 $k\ge d$。由支撑非负，
$$
\limsup_n\int_{x>L}x^d\,d\mu_n(x)
\le L^{d-k}M_k(\gamma)\le L^d(b_\gamma/L)^k.
$$
让 $k\to\infty$，说明任一固定幂的尾部积分趋零，特别是 $d=0$ 时的尾部质量。任取有界连续 $f$，在 $[0,L]$ 上以多项式 $P$ 一致逼近到误差 $\epsilon$。在区间外，$f$ 的积分由尾部质量控制，$|P|$ 的积分由有限个幂的尾部积分控制；它们都趋于零。$P$ 的整体积分则由矩收敛给出极限，即 $\int P\,d\mu_\gamma$。用 $\mu_\gamma$ 支撑在 $[0,L]$，得总误差的上极限不超过 $2\epsilon$，再令 $\epsilon\to0$。这是同一个样本事件上对全部有界连续函数的证明。证毕。

**推论 5.4（样本矩阵中实际为零的比例）。** 在同一条件下，
$$
\mu_{S_n}(\{0\})\longrightarrow (1-\gamma^{-1})_+,
\qquad
\frac{\operatorname{rank}(X_n)}{p_n}\longrightarrow\min(1,\gamma^{-1})
$$
几乎必然成立。

**证明。** 因为 $\ker S_n=\ker X_n^\top$，零特征值数是 $p_n-\operatorname{rank}(X_n)$，至少为 $(p_n-n)_+$，给出零比例的下极限。对上极限，取连续函数 $f_\epsilon(x)=(1-|x|/\epsilon)_+$，它覆盖零点的指示函数。由弱收敛，$\limsup_n\mu_{S_n}(\{0\})\le\int f_\epsilon\,d\mu_\gamma$。让 $\epsilon\downarrow0$，控制收敛给出上界 $\mu_\gamma(\{0\})$，和下界相同。证毕。

一般的弱收敛并不自动给出原子处概率的收敛，这里用矩阵秩补了所缺的下界。反过来，秩比例也不是「充分大以后每一张阵都满秩」的断言。

## 5.4　减样本均值，以及整体谱看不到的事情

若对每一行减去它在 $n$ 个样本中的平均值，写 $v=\mathbf 1_n/\sqrt n$，则中心化后的数据矩阵是 $X_n(I-vv^\top)$，其协方差（仍用分母 $n$）为

$$
S_n^{\mathrm c}=\frac{1}{n}X_n(I-vv^\top)X_n^\top
=S_n-\frac{1}{n}(X_nv)(X_nv)^\top.
\tag{5.10}
$$

$S_n^{\mathrm c}-S_n$ 的秩至多一，故由命题 3.1，它们的经验分布函数相差至多 $1/p_n$，共享整体极限。如果再把分母改成 $n-1$，所有特征值乘同一个趋于一的正数。弱收敛给出尾部紧性；在任一固定紧区间，换这一因子后有界连续检验函数的变化一致趋零，尾部用有界性控制。因此常用的 $n-1$ 版本也有同一个整体谱律。

当 $\gamma\ne1$，有 $a_\gamma>0$。这里的弱极限排除了大量正特征值落到 $(0,a_\gamma)$ 的固定子区间中，却不能排除**少数特征值**离开这一段的端点。例如从一组具有此极限的谱里改动一个非零特征值，它在经验测度上只占 $1/p_n$。若需要最大特征值、小的正特征值或边缘波动的结论，还要另做谱边分析，不能直接把密度支撑当成有限谱的逐点界。第三章的秩一外点正是这一差别的另一个例子。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（零附近的密度可以很高，却没有原子）。** 令 $\gamma=1$。证明 $\mu_1$ 是标准半圆随机变量的平方的分布。再求 $\epsilon\downarrow0$ 时 $\mu_1([0,\epsilon])$ 的首项，并说明它与零点有原子有什么不同。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（同时在谱段两边用变换）。** 令 $\gamma=4$。写出连续谱支撑与零点质量。分别求 $G_4(10)$ 和 $G_4(-1)$，在计算中明确应取哪支平方根，并用积分表达式解释两者为何异号。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（去掉零点再看转置尺度）。** $\gamma>1$ 时，令 $\lambda$ 服从 $\mu_\gamma$。求给定 $\lambda>0$ 后 $\lambda/\gamma$ 的分布。用密度换元核对它与练习 4.4 中 $X_n^\top X_n/p_n$ 的整体谱尺度相符。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（共同均值制造外点，不必改整体谱）。** 沿用练习 4.5 的 $X_n=Y_n+a\mathbf 1_{p_n}\mathbf 1_n^\top$。证明 $X_nX_n^\top-Y_nY_n^\top$ 的秩至多二，故两者除以 $n$ 后有同一个整体谱极限。再证明先减样本均值后，$X_n$ 和 $Y_n$ 的数据矩阵恰好相同。这个结论是否意味着未减样本均值的两个矩阵各阶谱矩也一样收敛？

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（整体谱里的间隙不是每张矩阵的间隙）。** 当 $\gamma\ne1$，证明 $\mu_{S_n}((0,a_\gamma/2])\to0$ 几乎必然。再构造一列确定的非负对角矩阵，它保持某个概率一样本的经验谱的弱极限与所有固定阶矩的极限，却使最小正特征值趋于零；要求零特征值个数也保持不变。

</div>

**延伸阅读。** [Marchenko 与 Pastur 的原论文](https://doi.org/10.1070/SM1967v001n04ABEH001994)研究大维随机矩阵的谱分布。本章的矩法先确定整体比例与零点质量，不给出精细谱边极限或最弱矩条件。
