# 第二十三章　偶维没有固定轴，为何同一组特征值会有两种定向

把上一章的固定轴拿掉，显然少了一组旋转方向，也便少了一组 Jacobian 因子。另一处变化藏在坐标计数里：只反转一张旋转平面时，已经找不到一根固定轴来补偿定向。于是一般位置的偶维矩阵中，特征值完全相同的两个矩阵仍可能不在同一个特殊正交共轭类。本章用斜对称部分的 Pfaffian 把这两类分开，并说明哪些积分可以安全地只看特征角的余弦。

## 23.1　偶数次反向才保留共轭类

取 $G=\mathrm{SO}(2m)$，本节先设 $m\ge2$。令 $T$ 为块对角旋转环面，沿用 $R(\theta)$ 的定义，但把最后的 $1$ 删去：
$$
 t_{\mathrm D}(\theta)=\operatorname{diag}\bigl(R(\theta_1),\ldots,R(\theta_m)\bigr).
$$
实谱分解仍给出这样的共轭代表：特征值 $-1$ 的重数因行列式为一而为偶数，$+1$ 的重数因总维数为偶数也为偶数，两者各自可以配成平面。若谱基总定向不对，反转一张平面的基便能补偿，只是该块角度会变成相反数。

还是取各 $\cos\theta_p$ 互异且没有角为 $0,\pi$ 的一般位置。交换任意两张平面不改变总定向；反转一张平面则贡献一个负号。因此两个一般位置环面点在 $\mathrm{SO}(2m)$ 内共轭，当且仅当其角可经平面置换与偶数次变号相互得到。这是充要条件：一般位置共轭必把原来各个唯一确定的旋转平面送到对应平面，平面映射保向时保持转角，反向时翻转转角。与单个一般位置环面点交换的矩阵则只能分别在原平面内旋转，仍恰为 $T$。于是共轭参数映射的重数为 $2^{m-1}m!$，而不是 $2^m m!$。

**例 23.1。** 若 $0<a<b<\pi$，四维矩阵 $R(a)\oplus R(b)$ 与 $R(-a)\oplus R(b)$ 的无序特征值完全相同，却不在 $\mathrm{SO}(4)$ 中共轭。允许反向的正交共轭会合并两类，因为它可以只反转第一张平面。

## 23.2　不用挑旋转平面也可以辨认定向

对实斜对称矩阵 $A$，在定向的标准基 $e_1,\ldots,e_{2m}$ 上写
$$
 \omega_A=\sum_{i<j}A_{ij}\,e_i\wedge e_j,\qquad
 \frac{\omega_A^m}{m!}
     =\operatorname{Pf}(A)\,e_1\wedge\cdots\wedge e_{2m}.
\tag{23.1}
$$
右端的系数定义了这里的 Pfaffian 符号约定。对任意实正交矩阵 $S$，左边的作用就是在每个楔积因子上应用 $S$，因为 $\omega_A$ 的斜对称系数按 $A\mapsto SAS^\mathsf T$ 变换。顶外幂乘以 $\det S$，所以
$$
 \operatorname{Pf}(SAS^\mathsf T)=\det(S)\operatorname{Pf}(A).
\tag{23.2}
$$
对 $A=g-g^\mathsf T$ 使用 (23.1)，每个旋转块只贡献 $-2\sin\theta_p$ 乘其平面面积元。不同块的二次外积相交换，且重复块的楔积为零。因此
$$
 \operatorname{Pf}\bigl(t_{\mathrm D}(\theta)-t_{\mathrm D}(\theta)^\mathsf T\bigr)
     =(-2)^m\prod_{p=1}^m\sin\theta_p .
\tag{23.3}
$$
这个数对保向共轭不变，按一次反向共轭变号。一般位置时它不为零。给定无序余弦，正是它的符号区分两类；绝对值已由余弦决定。不在一般位置时可能出现 $\sin\theta_p=0$，不能继续套用这一辨别。

## 23.3　积分时何时可以只留下余弦

**定理 23.2（偶维特殊正交群的 Weyl 积分）。** 对连续共轭不变的 $f$，有
$$
 \begin{aligned}
 \int_G f(g)\,dg
 &=\frac{1}{2^{m-1}m!}\int_{[0,2\pi)^m}
       f(t_{\mathrm D}(\theta))J_{\mathrm D}(\theta)
                          \prod_{p=1}^m\frac{d\theta_p}{2\pi},\\
 J_{\mathrm D}(\theta)
 &=\prod_{p<q}|1-e^{i(\theta_p-\theta_q)}|^2
             |1-e^{i(\theta_p+\theta_q)}|^2 .
 \end{aligned}
\tag{23.4}
$$

**证明。** 用[第二十二章](22_odd_special_orthogonal_weyl_density.md)的共轭参数换元，重数改为刚才算出的 $2^{m-1}m!$。角度方向与商体积的归一化相同；排除的角条件也仍是有限个低维子环面，经对角化映射对应到零测集。不同旋转平面间的楔积完全相同，产生相同的配对因子。$\Lambda^2\mathbb R^{2m}$ 中没有平面与固定轴相乘的那组方向，因此删去 $J_{\mathrm B}$ 中的全部单角因子就得到 $J_{\mathrm D}$。这个 Jacobian 在所取的一般位置非零。按重数做换元即得结果。$\square$

当 $f$ 只依赖于无序余弦，说成 $f(t_{\mathrm D}(\theta))=F(x_1,\ldots,x_m)$ 时，可用 (22.5) 直接推得全立方体上的密度
$$
 \frac{2^{(m-1)^2}}{m!\,\pi^m}
      \prod_{p<q}(x_p-x_q)^2
      \prod_{p=1}^m\frac{1}{\sqrt{1-x_p^2}} .
\tag{23.5}
$$
若 $f$ 在同谱两类上取不同值，则不能在这个公式里任取其中一个类的值。可以在每组无序余弦上先平均两类，再使用 (23.5)：固定一次反向的正交矩阵作共轭给出 $G$ 的自同构，保持归一化 Haar 测度并交换两类。特别地，$g\mapsto\operatorname{Pf}(g-g^\mathsf T)$ 全群积分为零。在角度公式 (23.4) 中也可以直接把 $\theta_1$ 换为 $-\theta_1$，从 (23.3) 与 (23.4) 看到相消。

例如在 $\mathrm{SO}(4)$ 中，(23.5) 是两个独立均匀角余弦的乘积测度乘 $(x_1-x_2)^2$。虽然各角不能独立抽取，有限阶迹矩可以通过这个因子和一元矩逐项计算。$m=1$ 的 $\mathrm{SO}(2)$ 是交换群，此时 (23.4) 仍成立，但原因更直接：空配对积为一、共轭无作用、环面就是整个群。不能把只属于高维的互换方向归给这一情形。

## 习题

<div data-mb-exercise="ch23-ex01">

取 $a=\pi/3$、$b=\pi/4$。求 $R(a)\oplus R(b)$ 与 $R(-a)\oplus R(b)$ 的 Pfaffian 指标 (23.3)。写出第一矩阵在环面上的四个一般位置同类角对。

</div>

<div data-mb-exercise="ch23-ex02">

用 (23.5) 直接求 $\mathrm{SO}(4)$ 的 $\mathbb E[(\operatorname{tr}g)^2]$。说明只需均匀角余弦的一元二阶与四阶矩。

</div>

<div data-mb-exercise="ch23-ex03">

若 $F$ 是无序余弦的任意有界可测函数，证明 $F(\cos\theta_1,\ldots,\cos\theta_m)\operatorname{Pf}(g-g^\mathsf T)$ 的 Haar 平均为零。说明证明所用的操作是一次反向正交共轭，不是把 $g$ 换成 $-g$。

</div>

<div data-mb-exercise="ch23-ex04">

把两种群的无序余弦都视作同一个立方体里的对称概率分布，记相应期望为 $\mathbb E_{\mathrm B},\mathbb E_{\mathrm D}$。求奇维分布对偶维分布的密度比，并从常数函数检验 $\mathbb E_{\mathrm D}\prod_{p=1}^m(1-x_p)$ 的值。

</div>

<div data-mb-exercise="ch23-ex05">

通过直接用角积分求 $\mathrm{SO}(2)$ 的 $\mathbb E[(\operatorname{tr}g)^2]$，并说明为什么把结果替换为习题 23.2 的值会错。

</div>

[本章习题解答](SOLUTIONS.md#第二十三章)
