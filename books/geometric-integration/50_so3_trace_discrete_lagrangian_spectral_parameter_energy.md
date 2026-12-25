# 第五十章　一个正交群上的离散 Lagrange 函数，为什么能以谱参数同时守住两个二次量

上一章由左不变离散作用量得到了余伴随轨道上的 Poisson 更新，但一般辛映射并不精确保 Hamilton 量。现在取正交群 $SO(3)$ 上一个特殊迹函数作为离散 Lagrange 函数，它在小步长下给出二阶群上积分，还拥有带谱参数的矩阵因子交换恒等式。通过这个恒等式提取两种二次量，即可证明一个特殊的二次 Hamilton 系统中精确守能。以下只研究抽象矩阵、群与积分结构。

## 50.1 正交群上的迹作用量

写 $\widehat v w=v\times w$，以此识别向量与三阶反对称矩阵，逆识别记为 $\vee$。有

$$
 [\widehat v,\widehat w]=\widehat{v\times w},\qquad
 \operatorname{tr}(\widehat v\,\widehat w)=-2v\cdot w.
$$

设 $J$ 为固定三阶对称正定矩阵，定义

$$
 \ell_h(F)=h^{-1}\operatorname{tr}((I-F)J),\quad
                    F\in SO(3),\quad h\ne0 .
 \tag{50.1}
$$

取 $\delta F=\widehat\xi F$，导数为 $-h^{-1}\operatorname{tr}(\widehat\xi FJ)$；对称部分与反对称矩阵的迹配对为零，所以

$$
 -\operatorname{tr}(\widehat\xi FJ)
 =-\tfrac12\operatorname{tr}(\widehat\xi(FJ-JF^T))
 =\xi\cdot(FJ-JF^T)^\vee .
$$

同理用 $\delta F=F\widehat\xi$ 得末端动量。由上一章 (49.5)，

$$
 \boxed{h\widehat m=FJ-JF^T,\qquad
        g'=gF,\qquad
        h\widehat m'=JF-F^TJ=F^T(h\widehat m)F.}
 \tag{50.2}
$$

因此 $m'=F^Tm$，长度 $\|m\|$ 和空间向量 $gm$ 精确保持。这里 $J=J^T$ 是迹微分化为反对称矩阵的关键。

## 50.2 正则分支、连续二次型与二阶精度

设 $j_1,j_2,j_3>0$ 为 $J$ 的特征值，定义

$$
 \mathcal I=(\operatorname{tr}J)I-J .
$$

在定向正交特征基上，特征值为 $j_2+j_3,j_1+j_3,j_1+j_2$，严格正。直接计算反对称矩阵的三个独立条目可得

$$
 \widehat\omega J+J\widehat\omega=\widehat{\mathcal I\omega}.
 \tag{50.3}
$$

在定向正交变基下恒等式保持。写 $F=\exp(h\widehat\omega)$，则在 $\omega$ 的有界邻域，

$$
 h^{-1}(FJ-JF^T)^\vee
       =\mathcal I\omega+O(h).
$$

左式由收敛指数级数光滑延拓至 $h=0$，其零步长处关于 $\omega$ 的导数为可逆的 $\mathcal I$。故每个固定动量 $m$ 附近由隐函数定理得到关于 $(m,h)$ 光滑的 $\omega(m,h)$，满足 $\omega(m,0)=\mathcal I^{-1}m$。当非零 $h$ 小时，因指数图在单位元附近正则， (50.2) 的第一式局部可逆。这并不保证远离单位元的其它根都不存在。

考虑 Hamilton 量 $H(m)=m\cdot\mathcal I^{-1}m/2$，记 $\omega_0=\mathcal I^{-1}m$。由上一章 (49.8) 的负 Lie–Poisson 括号及正则方程，

$$
 \dot g=g\widehat{\omega_0},\qquad
 \dot m=m\times\omega_0.
 \tag{50.4}
$$

因 $g'=gF$、$m'=F^Tm$，指数展开至一阶恰为 (50.4) 的一阶 Euler 项，所以离散步一致。

又因为 $J=J^T$，由迹的转置和循环性，$\operatorname{tr}(F^{-1}J)=\operatorname{tr}(FJ)$，所以 (50.1) 满足 (49.9)。这给出零步长附近相应分支的时间对称性。严格说明二阶：在局部坐标写 $\Phi_h(x)=x+hX(x)+h^2A(x)+O(h^3)$。展开 $\Phi_{-h}\Phi_h$，二次项为 $2A-DX\,X$；正逆相消迫使 $A=DX\,X/2$，与精确流二次 Taylor 项相同。故局部截断误差 $O(h^3)$；在固定有限时间上，精确轨道和离散轨道落在光滑正则邻域且满足通常一致稳定性条件时，全局误差为 $O(h^2)$。上一章同时证明辛性和动量约化的 Poisson 性。

## 50.3 带谱参数的矩阵乘积交换

令 $W=h\widehat m,W'=h\widehat m'$，固定非零 $h$，构造依赖实参数 $\lambda$ 的两因子

$$
 A(\lambda)=F+\lambda J,\qquad
 B(\lambda)=F^T-\lambda J .
$$

由 $FF^T=F^TF=I$，式 (50.2) 直接给

$$
 \begin{aligned}
 A(\lambda)B(\lambda)&=I-\lambda W-\lambda^2J^2,\\
 B(\lambda)A(\lambda)&=I-\lambda W'-\lambda^2J^2.
 \end{aligned}
 \tag{50.5}
$$

在 $\lambda=0$ 附近，$A(\lambda)$ 可逆，因此两个乘积相似。移去单位矩阵并除以 $-\lambda$（暂取 $\lambda\ne0$），得 $W+\lambda J^2$ 与 $W'+\lambda J^2$ 在这一开区间相似。特征多项式关于 $\lambda$ 也是多项式，故恒等式推广至全部实 $\lambda$。特别地，对任意正整数 $r$，

$$
 \boxed{\operatorname{tr}((W+\lambda J^2)^r)
   =\operatorname{tr}((W'+\lambda J^2)^r),\qquad\lambda\in\mathbb R.}
 \tag{50.6}
$$

这是强于单独 $W'=F^TWF$ 的谱恒等式，因为 $J^2$ 固定，不跟随 $F$ 共轭。一般的余伴随步没有同时满足 (50.2) 的两个因子方程，不能自行添加谱参数后声称仍等谱。

## 50.4 从三次迹提取第二个二次量

取 $r=3$，三个因子逐项展开。矩阵不必交换，但含两个 $W$、一个 $J^2$ 的三个项在循环迹下相等，所以 $\lambda$ 一次系数为 $3\operatorname{tr}(W^2J^2)$。比较 (50.6) 的系数，

$$
 \operatorname{tr}(W^2J^2)=\operatorname{tr}((W')^2J^2).
 \tag{50.7}
$$

由向量三重积，$\widehat m^2=mm^T-\|m\|^2I$，从而

$$
 h^{-2}\operatorname{tr}(W^2J^2)
   =m^TJ^2m-\|m\|^2\operatorname{tr}(J^2).
$$

使用已有的长度保持以及 $h\ne0$，推出第二个二次不变量

$$
 \boxed{(m')^TJ^2m'=m^TJ^2m.}
 \tag{50.8}
$$

这是每个给定非零步长的合法解之间的等式。如果不同步采用不同非零步长，仍然逐步保持该量；但按状态选步长一般可能破坏 Poisson 性，第十一章的限制依然有效。

## 50.5 为何第二个二次量恰好保证能量保持

**定理 50.1。** 对任意三阶对称正定矩阵 $J$ 及任何满足 (50.2) 的非零步长解，$H(m)=m^T\mathcal I^{-1}m/2$ 精确保持。

**证明。** 设 $s=j_1+j_2+j_3$、$q=j_1j_2+j_1j_3+j_2j_3$、
$D=(s-j_1)(s-j_2)(s-j_3)>0$。对互异编号 $i,j,k$，

$$
 \frac{D}{s-j_i}=(s-j_j)(s-j_k)
 =(j_i+j_k)(j_i+j_j)=j_i^2+q .
$$

在特征基上逐项使用该等式，得

$$
 \boxed{\mathcal I^{-1}=\frac{J^2+qI}{D}.}
 \tag{50.9}
$$

它不需要特征值互异，因为没有除以特征值之差。因此

$$
 2D H(m)=m^TJ^2m+q\|m\|^2 .
$$

左右两种二次量均已由 (50.2) 与 (50.8) 证明守恒，故能量精确保持。证毕。

当 $J$ 为数乘单位矩阵时，第二个二次不变量不再独立；当 $m$ 在 $J$ 的至少两个不同特征子空间上都有非零分量时，两个二次型的梯度线性无关，因此在此类点它们的共同水平集局部为一维。即使如此，守恒并不表示一步恰走到了连续轨道名义时刻 $h$ 处，仍可能存在相位误差。这里的能量保持依赖具体矩阵因式分解及三维恒等式 (50.9)，与一般辛方法所只能保证的几何结构保持不同。

## 习题

<div data-mb-exercise="ch50-ex01">

**练习 50.1。** 令 $J=\operatorname{diag}(1,2,4)$，计算 $\widehat\omega J+J\widehat\omega$ 的三个独立条目，验证 (50.3)。

</div>

<div data-mb-exercise="ch50-ex02">

**练习 50.2。** 若 $F$ 为第三坐标轴的标准转角 $\vartheta$ 正交矩阵，$J=\operatorname{diag}(j_1,j_2,j_3)$，由 (50.2) 求 $m,m'$。给定小 $hm_3$ 时求单位元附近的 $\vartheta$。

</div>

<div data-mb-exercise="ch50-ex03">

**练习 50.3。** 逐项乘开 (50.5)，再展开 (50.6) 中的平方迹，说明其 $\lambda$ 一次系数为何不能产生独立的新二次守恒量。

</div>

<div data-mb-exercise="ch50-ex04">

**练习 50.4。** 对 $J=\operatorname{diag}(1,2,4)$，求 $q,D$ 与 (50.9) 给出的能量系数。若 $\|m\|^2=3,\ m^TJ^2m=21$，求 $H(m)$。

</div>

<div data-mb-exercise="ch50-ex05">

**练习 50.5。** 设 $J=jI$，$j>0$。验证 $H=\|m\|^2/(4j)$ 及近零分支 $m'=m$，比较构形增量的离散角与连续角，说明守恒为什么不等于时间精确。

</div>

[查看本章题解](SOLUTIONS.md#第五十章)
