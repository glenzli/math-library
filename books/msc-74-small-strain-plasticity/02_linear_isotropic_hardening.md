# 第二章　反向塑性变形怎样改变下一次屈服

试件先被拉到塑性区，再反向压缩到发生塑性流动。拉伸留下的正塑性应变可以被反向压缩的一部分抵消，但两个方向上都已经发生了塑性变形。如果再次屈服所需的应力幅值随塑性变形累积而增大，当前塑性应变的一个有符号数便不够用了。还需要记录每一段塑性应变变化的大小。

## 2.1　保留累积塑性应变

沿用一维关系 $\sigma=E(\varepsilon-p)$，其中 $E>0$，总应变 $\varepsilon$ 和塑性应变 $p$ 取拉伸为正。另设无量纲内部变量 $\alpha\ge0$，称为**累积塑性应变**。从上一步 $(p_-,\alpha_-)$ 更新到 $(p,\alpha)$ 时规定

$$
\alpha=\alpha_-+|p-p_-|.
$$

因此 $\alpha$ 单调不减，$p$ 则可以经反向加载而减小或变号。若初始二者均为零，由三角不等式得到 $|p|\le\alpha$。

线性各向同性硬化假设当前屈服半宽为

$$
Y(\alpha)=Y_0+H\alpha,\qquad Y_0>0,\qquad H\ge0.
$$

初始屈服应力 $Y_0$ 和硬化模量 $H$ 与应力同单位。准许应力区间为 $[-Y(\alpha),Y(\alpha)]$，因而硬化使拉、压两侧的应力幅值上限同时增大。每单位参考体积的储能取为

$$
\Psi(\varepsilon,p,\alpha)=\frac E2(\varepsilon-p)^2+\frac H2\alpha^2.
$$

第一项来自弹性应变，第二项是硬化储能。塑性耗散取 $Y_0$ 乘累积塑性应变的增加量，具有相同的能量密度单位。

## 2.2　弹性预测和塑性校正

给定本步总应变 $\varepsilon$，在

$$
(q,\eta)\in\mathbb R^2,\qquad \eta\ge\alpha_-+|q-p_-|
$$

上最小化 $\Psi(\varepsilon,q,\eta)+Y_0(\eta-\alpha_-)$。这个可行条件允许试探比所需更大的累积值，实际最小点会选取最小的可行 $\eta$。

**定理 2.1（各向同性硬化的标量更新）** 设 $E>0$、$Y_0>0$、$H\ge0$，已知 $p_-\in\mathbb R$、$\alpha_-\ge0$ 与本步 $\varepsilon\in\mathbb R$。记 $\sigma^{\rm tr}=E(\varepsilon-p_-)$、$Y_-=Y_0+H\alpha_-$，并令 $t=\operatorname{sgn}(\sigma^{\rm tr})$，其中 $\operatorname{sgn}(0)=0$。则增量问题的唯一解为

$$
\begin{aligned}
\Delta\gamma&=\frac{\max(|\sigma^{\rm tr}|-Y_-,0)}{E+H},\\
p&=p_-+t\Delta\gamma,\qquad \alpha=\alpha_-+\Delta\gamma,\\
\sigma&=\sigma^{\rm tr}-Et\Delta\gamma.
\end{aligned}
$$

若 $\Delta\gamma=0$，应力不超过旧的屈服半宽。若 $\Delta\gamma>0$，应力的大小恰等于更新后的屈服半宽 $Y_0+H\alpha$，符号为 $t$。

**证明。** 固定 $q$ 时，目标函数随 $\eta$ 的导数为 $H\eta+Y_0>0$，因为可行 $\eta\ge\alpha_-\ge0$。所以最小点必有 $\eta=\alpha_-+|q-p_-|$。令 $\delta=q-p_-$，消去与 $\delta$ 无关的常数，问题化为最小化

$$
\frac{E+H}{2}\delta^2-\sigma^{\rm tr}\delta+Y_-|\delta|.
$$

这是严格凸的分段二次函数。在 $\delta=0$ 的左右导数是 $-\sigma^{\rm tr}-Y_-$ 和 $-\sigma^{\rm tr}+Y_-$。若 $|\sigma^{\rm tr}|\le Y_-$，两导数夹住零，故唯一最小点是零。若 $\sigma^{\rm tr}>Y_-$，右侧的导数在 $\delta=(\sigma^{\rm tr}-Y_-)/(E+H)>0$ 处为零。若 $\sigma^{\rm tr}<-Y_-$，左侧的导数在 $\delta=(\sigma^{\rm tr}+Y_-)/(E+H)<0$ 处为零。它们分别是各自情形的唯一最小点，合写成 $\delta=t\Delta\gamma$。

在塑性分支，定义给出 $|\sigma^{\rm tr}|=Y_-+(E+H)\Delta\gamma$。因此

$$
t\sigma=|\sigma^{\rm tr}|-E\Delta\gamma
=Y_-+H\Delta\gamma=Y_0+H\alpha>0.
$$

此式同时核对了修正应力的符号和更新后的屈服条件。在弹性分支，$\alpha$ 与 $p$ 都未变，直接保留试应力。取 $H=0$ 时，$p$ 和 $\sigma$ 的更新退化为第一章的理想弹塑性。

## 2.3　首次加载的斜率与反向屈服

从无应力的初始状态 $p=\alpha=0$ 单调拉伸。屈服前有 $\sigma=E\varepsilon$，首次屈服发生在 $\varepsilon_y=Y_0/E$。屈服后的任一步若之前已经在正屈服边界，则 $\sigma^{\rm tr}=Y_-+E\Delta\varepsilon$，所以 $\Delta\gamma=E\Delta\varepsilon/(E+H)$。跨过首次屈服的那一步，只把越过 $\varepsilon_y$ 后的应变计入这个比例。由同方向增量相加，沿整段上升有

$$
p=\alpha=\frac{E}{E+H}(\varepsilon-\varepsilon_y),\qquad
\sigma=Y_0+\frac{EH}{E+H}(\varepsilon-\varepsilon_y)
\quad(\varepsilon\ge\varepsilon_y).
$$

屈服后的切线模量是 $EH/(E+H)$。反向卸载先进入弹性分支，保持 $p,\alpha$ 不变，斜率恢复为 $E$。反向达到压缩屈服的总应变为 $p-(Y_0+H\alpha)/E$，此时的应力为 $-(Y_0+H\alpha)$。再继续压缩才开始增加新的累积塑性应变。

取 $E=100\,000\,\mathrm{MPa}$、$Y_0=100\,\mathrm{MPa}$、$H=25\,000\,\mathrm{MPa}$，从初始状态加载到 $\varepsilon=0.002$。试应力为 $200\,\mathrm{MPa}$，校正量 $\Delta\gamma=100/125\,000=0.0008$，实际应力为 $120\,\mathrm{MPa}$。随后卸到零应力时 $\varepsilon=0.0008$，反向达到压缩屈服时 $\varepsilon=0.0008-0.0012=-0.0004$。若采用同一 $E,Y_0$ 的理想模型，则在峰值处 $\sigma=100\,\mathrm{MPa}$、$p=0.001$，卸到 $\varepsilon=0$ 时已达到压缩屈服。

硬化塑性段上有 $\sigma\,dp=(Y_0+H\alpha)\,d\alpha$，因为 $dp$ 的方向与应力相同且 $d\alpha=|dp|$。弹性段上 $dp=d\alpha=0$。所以沿以上分段路径，储能微分为

$$
d\Psi=\sigma\,d\varepsilon-\sigma\,dp+H\alpha\,d\alpha
=\sigma\,d\varepsilon-Y_0\,d\alpha.
$$

一部分塑性功提高了硬化储能，耗散部分则由初始屈服应力 $Y_0$ 乘累积量的增量给出。第三章要处理多个应变分量同时变化的材料点，塑性方向需要由偏应力的几何位置确定。

## 习题

<div data-mb-exercise="isotropic-hardening-first-correction">

**练习 2.1** 取 $E=200\,000\,\mathrm{MPa}$、$H=50\,000\,\mathrm{MPa}$、$Y_0=200\,\mathrm{MPa}$。从 $p_-=\alpha_-=0$ 一步加载到 $\varepsilon=0.002$，求试应力、塑性增量、实际应力及更新后的屈服半宽。

</div>

<div data-mb-exercise="isotropic-hardening-reversal">

**练习 2.2** 沿用正文 $E=100\,000\,\mathrm{MPa}$、$H=25\,000\,\mathrm{MPa}$、$Y_0=100\,\mathrm{MPa}$ 的算例。从峰值状态 $p_-=\alpha_-=0.0008$ 将总应变减至 $-0.001$。求更新后的 $p,\alpha,\sigma$，解释 $p$ 与 $\alpha$ 的变化方向。

</div>

<div data-mb-exercise="isotropic-hardening-compare-perfect">

**练习 2.3** 取 $E=100\,000\,\mathrm{MPa}$、$Y_0=100\,\mathrm{MPa}$。从初始状态拉伸至 $\varepsilon=0.0025$，分别用理想弹塑性和 $H=50\,000\,\mathrm{MPa}$ 的线性硬化模型计算 $\sigma,p$。比较两模型屈服后的切线模量。

</div>

<div data-mb-exercise="isotropic-hardening-energy-accounting">

**练习 2.4** 在正文首次加载至 $\varepsilon=0.002$ 的硬化算例中，用应力–应变图的分段面积求机械功。再求峰值时的弹性储能、硬化储能，以及加载耗散，核对三项之和。

</div>

<div data-mb-exercise="isotropic-hardening-identify-modulus">

**练习 2.5** 假定已知弹性模量 $E$，测得首次单调拉伸的塑性段斜率 $M$。在本章模型中，当 $0\le M<E$ 时，如何求出 $H$？若 $E=120\,000\,\mathrm{MPa}$、$M=30\,000\,\mathrm{MPa}$，求 $H$，并说明 $M=E$ 是否能由有限 $H$ 获得。

</div>
