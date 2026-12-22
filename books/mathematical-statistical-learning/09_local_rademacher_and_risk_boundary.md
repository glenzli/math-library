# 第九章　只研究靠近最优值的那一圈规则

从全部候选中挑经验风险最小的规则，起初看似必须同时控制所有规则的波动。但证明它接近最优，有时只需在一个恰当的风险半径上守住边界：如果一条远处的规则在样本上赢了，而且向最优规则靠近的过程不会弄丢这场胜利，它就会在穿过边界时留下反例。这个想法让局部随机复杂度而非整个模型的最坏复杂度决定风险尺度。本章先建立这个“过边界”论证，再完整算一个有二阶矩曲率的平方损失例子。

## 9.1 给超额损失指定一个风险半径

沿用第八章的 $P,P_n$。设 $\mathcal G$ 为一组实的超额损失，$Pg\ge0$ 且 $0\in\mathcal G$。对确定的 $r>0$，写
$$
\mathcal G(r)=\{g\in\mathcal G:Pg\le r\},\qquad
D_n(r)=\sup_{g\in\mathcal G(r)}(P-P_n)g.
$$
这是用真实风险定义的分析集合，不是在样本上直接筛选待选规则。对于函数集 $\mathcal A$，记
$$
\mathfrak R_n(\mathcal A)=\mathbb E_{Z,\sigma}
 \sup_{g\in\mathcal A}\frac1n\sum_i\sigma_i g(Z_i),
$$
其中 $\sigma_i$ 为独立的公平正负号，并与样本独立；用的是单侧、不加绝对值的复杂度。为免去可测性问题，可以先设这些函数类可数；若类可由确定的可数稠密子类取得同样上确界，也可在该子类上计算。后面的参数例子将验证这一点。

**命题 9.1（固定半径的单侧偏差界）。** 设在半径 $r$ 处，所有 $g\in\mathcal G(r)$ 满足 $|g(z)|\le B\sqrt r$，并且 $\mathfrak R_n(\mathcal G(r))\le A\sqrt{r/n}$，其中 $A,B$ 是非负常数。则以至少 $1-\delta$ 的概率，
$$
D_n(r)\le \sqrt{\frac rn}\left(2A+B\sqrt{2\log(1/\delta)}\right),
\qquad 0<\delta<1 .
\tag{9.1}
$$

**证明。** 第六章的单侧对称化给 $\mathbb E D_n(r)\le2\mathfrak R_n(\mathcal G(r))$。更换一个样本时，每个 $(P-P_n)g$ 的变化至多 $2B\sqrt r/n$，上确界也有同样差界，所以由第六章采用的有界差不等式，以概率至少 $1-\delta$ 有
$$
D_n(r)\le \mathbb E D_n(r)+2B\sqrt r\sqrt{\frac{\log(1/\delta)}{2n}} .
$$
代入复杂度上界即得式（9.1）。若 $B=0$，局部内所有函数在样本与总体上都为零，结论直接成立。值得注意的是，更换记录时比较的是同一个由 $P$ 确定的局部类；若把筛选条件换成 $P_n g\le r$，换数据还会改集合，刚才的计算就不能照抄。

## 9.2 把超出边界的候选缩回边界

**命题 9.2（星形缩放与经验极小）。** 设 $\mathcal G$ 对向零缩放封闭：$g\in\mathcal G$、$0\le s\le1$ 时 $sg\in\mathcal G$。若 $D_n(r)<r$，则每个 $P_n g\le0$ 的 $g\in\mathcal G$ 都满足 $Pg<r$。

**证明。** 若某个 $g$ 有 $Pg\ge r$，取 $s=r/Pg\in(0,1]$，令 $h=sg$。这个 $h$ 属于原类且 $Ph=r$；按假设 $P_n h=sP_n g\le0$。于是 $(P-P_n)h\ge r$，与 $D_n(r)<r$ 矛盾。

若上一节的两个局部上界对所有正半径成立，记 $C_\delta=2A+B\sqrt{2\log(1/\delta)}$。对 $C_\delta>0$，可事先选定
$$
r=\frac{4 C_\delta^2}{n},
\tag{9.2}
$$
使式（9.1）右边等于 $r/2$，因此以同一个概率保证每个在经验上不输给参考规则的候选的真实差小于 $r$。这是求解 $\sqrt{r/n}$ 小于 $r$ 的条件，不需要在数据里试探多个半径。若原来的 $\mathcal G$ 并不星形，可以换成它向零缩放的集合并在该集合上重新核对局部上界。仅仅对原来的小球验证式（9.1），不自动给远处候选作保证。若原类可数，扩张后的局部上确界仍可逐条 $g$ 在其允许缩放的系数区间上，用可数稠密系数来取；相关的偏差和符号和都随系数连续。

## 9.3 平方损失：缩放参数，不必缩放损失函数

设 $X\in\mathbb R^d$、$\|X\|\le L$，$|Y|\le1$。候选参数集 $W$ 非空、紧且凸；在一个固定的全概率输入集合上，所有 $w\in W$ 的预测 $|w^\top X|\le1$。假设 $w_\star\in W$ 使 $\mathbb E[Y\mid X]=w_\star^\top X$，并且
$\Sigma=\mathbb E XX^\top\succeq \kappa I_d$，其中 $\kappa>0$。定义
$$
\ell_w(X,Y)=\tfrac14(w^\top X-Y)^2,\qquad
g_w=\ell_w-\ell_{w_\star}.
$$
满条件均值的设定使 $w_\star$ 成为总体最小值的取得者；这里更重要的是它给出一个精确的局部半径关系。

**定理 9.3（有曲率的平方损失局部快率）。** 在这些假设下，取任意 $0<\delta<1$，令 $\hat w$ 为任一个样本风险极小点。存在一个概率至少为 $1-\delta$ 的样本事件，在该事件上每个这样的 $\hat w$ 都满足
$$
P g_{\hat w}\le
 \frac{16 L^2}{\kappa n}\left(2+\sqrt{2\log(1/\delta)}\right)^2 .
\tag{9.3}
$$

**证明。** 展开平方并先给定 $X$，交叉项期望因条件均值模型为零，所以
$$
P g_w=\tfrac14(w-w_\star)^\top\Sigma(w-w_\star).
$$
若 $Pg_w\le r$，就有 $\|w-w_\star\|\le2\sqrt{r/\kappa}$。因平方损失 $(a-y)^2/4$ 在 $a,y\in[-1,1]$ 时对 $a$ 是 $1$-Lipschitz，故 $|g_w(z)|\le2L\sqrt{r/\kappa}$。另一方面给定样本，各 $g_w(Z_i)$ 是打分扰动 $t_i=(w-w_\star)^\top X_i$ 经过 $1$-Lipschitz 的变换；变换可先将 $w_\star^\top X_i+t_i$ 截到 $[-1,1]$，使全实轴上也满足此常数，且不改变候选函数值。用第七章的收缩不等式和 Cauchy–Schwarz，
$$
\begin{aligned}
\mathbb E_\sigma\sup_{w:Pg_w\le r}\frac1n\sum_i\sigma_i g_w(Z_i)
&\le\frac{2\sqrt{r/\kappa}}n\mathbb E_\sigma\Big\|\sum_i\sigma_i X_i\Big\|\\
&\le\frac{2 L}{\sqrt\kappa}\sqrt{\frac rn}.
\end{aligned}
$$
在最后一步，平方范数的交叉项在正负号平均下为零。每个局部参数集是确定的紧子集，样本风险与真实风险对 $w$ 连续；对每份符号也同样连续。因此各上确界均可在可数稠密子集上取，不需假设整个 $W$ 可数。可在式（9.1）取 $A=B=2L/\sqrt\kappa$，并选式（9.2）的 $r$，得到 $D_n(r)\le r/2$。

虽然原损失类未必对向零缩放封闭，参数集 $W$ 是凸的。若 $P g_{\hat w}\ge r$，沿线段取
$w_s=(1-s)w_\star+s\hat w$，其中 $s=\sqrt{r/(Pg_{\hat w})}$。风险的二次型恰给 $Pg_{w_s}=r$，经验平方损失的凸性又给 $P_n g_{w_s}\le sP_n g_{\hat w}\le0$。这与 $D_n(r)\le r/2$ 矛盾，于是式（9.3）成立。极小点存在，因为样本目标连续且 $W$ 紧；论证在同一事件上对所有极小点成立。

式（9.3）是一个便于直接复核的充分界，而不是最佳常数。当样本的输入范数上界为 $L$ 时，$d\kappa\le\operatorname{tr}(\Sigma)=\mathbb E\|X\|^2\le L^2$，所以界里虽没有显写 $d$，$L^2/\kappa$ 也至少是 $d$。若想在同一结论里保留各个特征方向的曲率，需要进一步用局部椭球代替本章的欧氏球上界。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 在命题 9.2 的星形类中，若只能保证 $P_n\hat g\le a$（$a\ge0$），且给定半径 $r$ 上有 $D_n(r)\le r/2$。证明当 $r>2a$ 时仍有 $P\hat g<r$。说明为什么不能只在 $\hat g$ 已经属于局部类时使用偏差界。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 设 $X=L S e_J$，$J$ 在 $\{1,\ldots,d\}$ 均匀、$S$ 为独立的公平正负号。求 $\Sigma$，并说明式（9.3）中的 $L^2/\kappa$ 如何随 $d$ 变化；设其他假设仍满足，写出其对应的样本规模阶。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 给定两条特征 $x_1,x_2$，范数都为 $L>0$，对线性扰动球 $\{u:\|u\|\le a\}$（$a>0$）计算单侧经验 Rademacher 复杂度。当 $x_1,x_2$ 正交，或两条特征完全相同，分别给出精确值，并比较用迹上界所得的值。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 构造一个只有两条函数 $\{0,g\}$ 的类，使某个 $r>0$ 有 $D_n(r)=0$，却有样本使经验极小点为 $g$ 且 $Pg>r$。再说明对这个类取向零缩放后的集合，在哪一步阻止了错误推断。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 若平方损失模型的 $\Sigma$ 非满秩，证明 $X$ 几乎必然落在 $\operatorname{ran}\Sigma$。说明通过对 $W$ 的正交投影，怎样以最小非零特征值代替 $\kappa$ 使用式（9.3），并讨论 $\Sigma=0$ 的情形。

</div>
