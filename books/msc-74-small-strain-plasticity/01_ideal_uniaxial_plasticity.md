# 第一章　卸去载荷后，为什么试件还会伸长

缓慢拉伸一根短试件，先记录应力和伸长。若始终保持弹性，卸载沿原来的直线回到起点。若超过屈服点，卸至零应力时，试件却还可能比拉伸前长。为了用同一条弹性规律描述两次卸载，需要在总应变中分出一项会随加载改变、卸载时又能保留下来的量。应力–应变曲线还记录了外界做的功，沿卸载段能取回其中一部分。

## 1.1　把总应变分成可恢复的部分和塑性部分

在一维材料点上，给定无量纲的总应变 $\varepsilon$，取拉伸为正。对均匀拉伸的短试件，可用相对伸长 $(L-L_0)/L_0$ 表示这个小应变，其中 $L_0>0$ 为参考长度。用加法模型分解

$$
\varepsilon=\varepsilon_{\rm e}+p,\qquad
\sigma=E\varepsilon_{\rm e}=E(\varepsilon-p).
$$

$p\in\mathbb R$ 为塑性应变，$\varepsilon_{\rm e}$ 为弹性应变，$\sigma\in\mathbb R$ 为一维正应力，$E>0$ 为弹性模量。应力与模量使用同一应力单位，本文的数值表用 $\mathrm{MPa}$。每单位参考体积的弹性储能为 $\psi(\varepsilon,p)=E(\varepsilon-p)^2/2$，对给定 $p$ 求应变导数得到 $\sigma$。能量密度的量纲与应力相同，$1\,\mathrm{MPa}=10^6\,\mathrm{J/m^3}$。

理想弹塑性给一个固定屈服应力 $Y>0$。在第 $n$ 个载入步中，总应变 $\varepsilon_n$ 是输入，上一步的塑性应变 $p_{n-1}$ 是已知状态。本步要求

$$
|\sigma_n|\le Y,\qquad
\sigma_n(p_n-p_{n-1})=Y|p_n-p_{n-1}|.
$$

应力严格处于区间内部时，第二式强制塑性应变不变。若本步产生塑性增量，末端应力必须位于同方向的屈服端点。达到端点本身也允许零增量。

## 1.2　由增量能量算应力

保持上一步塑性应变不变，先算**试应力** $\sigma^{\rm tr}=E(\varepsilon_n-p_{n-1})$。若它越过屈服边界，需要求新的塑性应变。每单位体积的增量问题是

$$
\min_{q\in\mathbb R}
\left\{\frac E2(\varepsilon_n-q)^2+Y|q-p_{n-1}|\right\}.
$$

这里把弹性储能与本步塑性耗散相加，$Y|q-p_{n-1}|$ 是改变塑性应变付出的耗散量。增量问题只使用本步应变和已有状态。

**定理 1.1（理想弹塑性的应力修正）** 对任意 $\varepsilon_n,p_{n-1}\in\mathbb R$，上述增量问题有唯一最小点 $p_n$。应力和塑性应变满足

$$
\sigma_n=\min\bigl(Y,\max(-Y,\sigma^{\rm tr})\bigr),\qquad
p_n=\varepsilon_n-\sigma_n/E.
$$

这也是同时满足应力关系和本章两条屈服、演化条件的唯一状态。

**证明。** 写 $q_0=p_{n-1}$。目标函数在 $q<q_0$ 与 $q>q_0$ 上的导数分别为 $E(q-\varepsilon_n)-Y$ 与 $E(q-\varepsilon_n)+Y$，两支的导数都严格递增。在折点 $q_0$ 的左、右导数是 $-\sigma^{\rm tr}-Y$ 和 $-\sigma^{\rm tr}+Y$。

当 $|\sigma^{\rm tr}|\le Y$，左导数非正且右导数非负，函数在折点前递减、折点后递增，唯一最小点是 $q_0$。若 $\sigma^{\rm tr}>Y$，右支导数的零点是 $\varepsilon_n-Y/E$，严格位于 $q_0$ 右侧。在它左侧导数为负，在它右侧为正，所以该点唯一最小，给出 $\sigma_n=Y$ 和正的塑性增量。若 $\sigma^{\rm tr}<-Y$，左支导数在 $\varepsilon_n+Y/E<q_0$ 处为零，并从负变正，故此点唯一最小，此时 $\sigma_n=-Y$ 且塑性增量为负。三种情形都符合屈服与演化条件。

反过来，一个满足条件的状态若有零塑性增量，则应力等于试应力且位于 $[-Y,Y]$。若增量为正，就须有 $\sigma_n=Y$，而 $\sigma^{\rm tr}=\sigma_n+E(p_n-p_{n-1})>Y$。增量为负时同一等式给出 $\sigma^{\rm tr}<-Y$。因此各可行状态只能落在上面的相应分支。

## 1.3　卸载曲线与塑性功

从已容许的状态开始，相邻两步的试应力可写成 $\sigma_{n-1}+E(\varepsilon_n-\varepsilon_{n-1})$。若总应变沿一段路径单调增加，它不会从已容许的前一步应力越出下端点，故每步只需在 $Y$ 处取上界。正增量在同一段上可以相加，因为对 $b,c\ge0$ 有 $\min(Y,\min(Y,a+b)+c)=\min(Y,a+b+c)$。在单调减少段上，则只需在 $-Y$ 处取下界，两个非正增量也可用相应的最大值恒等式合并。因此给定分段单调的应变路径，在每一段中细分应变步长和改变经历时间都不影响同一应变位置的响应。这就是这里的率无关性。

取 $E=100\,000\,\mathrm{MPa}$、$Y=100\,\mathrm{MPa}$，从 $\varepsilon=p=0$ 开始单调拉伸。屈服应变为 $Y/E=0.001$。继续拉伸至 $\varepsilon=0.0018$ 时，应力仍为 $100\,\mathrm{MPa}$，塑性应变为 $0.0018-0.001=0.0008$。随后降低总应变，应力先以斜率 $E$ 沿弹性直线下降，$p$ 保持原值。到 $\varepsilon=0.0008$ 时，$\sigma=0$。撤掉外力留下的相对伸长正是 $0.0008$。

在这些分段直线上的微分关系为 $d\psi=\sigma(d\varepsilon-dp)$。因此每单位体积的机械功 $\int\sigma\,d\varepsilon$ 等于储能变化加上 $\int\sigma\,dp$。弹性分支上 $dp=0$，塑性分支上 $\sigma\,dp=Y|dp|$，所以后一项等于 $Y$ 乘塑性应变的总变差，即各单调塑性段的应变变化绝对值之和。上述加载中，弹性段的功是 $\frac12 Y(0.001)=0.05\,\mathrm{MPa}$，屈服后的功为 $Y(0.0008)=0.08\,\mathrm{MPa}$。卸到零应力可回收 $0.05\,\mathrm{MPa}$ 的弹性能，余下的 $0.08\,\mathrm{MPa}$ 为塑性耗散。

若同一试件再次沿原方向加载，本章模型的屈服应力仍为 $Y$。下一章改变这一材料假设，让此前累计的塑性变形进入屈服条件。

## 习题

<div data-mb-exercise="uniaxial-perfect-yield-threshold">

**练习 1.1** 取 $E=200\,000\,\mathrm{MPa}$、$Y=200\,\mathrm{MPa}$，从无应力且无塑性应变的状态依次加载到 $\varepsilon=0.0005,0.001,0.0015$。逐次计算应力与塑性应变，并标出恰到屈服且仍没有塑性增量的一步。

</div>

<div data-mb-exercise="uniaxial-perfect-reverse-yield">

**练习 1.2** 取 $E=100\,000\,\mathrm{MPa}$、$Y=100\,\mathrm{MPa}$。从初始 $\varepsilon=p=0$ 拉伸到 $\varepsilon=0.0025$，再减小总应变至零。找出卸载中应力第一次为零以及第一次到达压缩屈服的应变，并求终点的 $\sigma,p$。

</div>

<div data-mb-exercise="uniaxial-perfect-monotone-refinement">

**练习 1.3** 取 $E=100\,000\,\mathrm{MPa}$、$Y=100\,\mathrm{MPa}$，已有 $\varepsilon_0=0.0001,p_0=0.0004$。将总应变依次升到 $0.0007,0.0014,0.0020$，逐次求 $\sigma,p$。与从初态直接升到 $0.0020$ 的更新比较。

</div>

<div data-mb-exercise="uniaxial-perfect-unloading-work">

**练习 1.4** 取 $E=80\,000\,\mathrm{MPa}$、$Y=160\,\mathrm{MPa}$，从初始 $\varepsilon=p=0$ 加载到 $\varepsilon=0.0035$ 再卸至应力为零。计算加载所做的功、卸载可回收的能量，以及整个历程的塑性耗散，均按单位参考体积计。

</div>

<div data-mb-exercise="uniaxial-perfect-history-counterexample">

**练习 1.5** 记 $\varepsilon_y=Y/E$。分别从初始 $\varepsilon=p=0$ 加载到 $1.8\varepsilon_y$ 与 $-1.8\varepsilon_y$，再在两种情况下都将总应变单调改回零。比较最终的应力及塑性应变，并判断回程中是否有反向塑性流动。

</div>
