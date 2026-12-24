# 第九十三章 双随机评价额外梯度法与真正的期望遍历间隙

第87章的额外梯度法在单调变分不等式中采用预测点和校正点；若映射只能通过带噪估计取得，预测点本身便依赖随机信息。在此情形中，不能将所有噪声都简单视为期望为零，也不能把每个固定比较点的期望不等式直接变成对所有比较点取上确界后的期望。本章精确区分两次评价的条件信息，建立路径上的一步不等式，并用鞅差控制统一间隙，给出随机额外梯度法的可验证误差率。

## 93.1 问题与随机信息模型

令 $C\subset\mathbb R^d$ 为非空闭凸集，$F:C\to\mathbb R^d$ 满足单调性与 Lipschitz 条件

$$
\langle F(x)-F(y),x-y\rangle\ge0,\qquad
\|F(x)-F(y)\|\le L\|x-y\|.
$$

变分不等式要求找到 $x_*\in C$，使 $\langle F(x_*),u-x_*\rangle\ge0$ 对每个 $u\in C$ 成立。记 $P_C$ 为 Euclidean 正交投影。取确定性正步长 $\gamma_k$，给定初值 $x_0\in C$，随机额外梯度迭代为

$$
y_k=P_C(x_k-\gamma_k(F(x_k)+\epsilon_k)),\qquad
x_{k+1}=P_C(x_k-\gamma_k(F(y_k)+\delta_k)).
$$

令 $\mathcal F_k$ 包含截至 $x_k$ 的全部历史，$\mathcal G_k$ 再包含本次预测评价及 $y_k$。要求

$$
\begin{aligned}
\mathbb E[\epsilon_k\mid\mathcal F_k]&=0,&
\mathbb E[\|\epsilon_k\|^2\mid\mathcal F_k]&\le\sigma^2,\\
\mathbb E[\delta_k\mid\mathcal G_k]&=0,&
\mathbb E[\|\delta_k\|^2\mid\mathcal G_k]&\le\sigma^2.
\end{aligned}
$$

这里 $\mathcal F_k\subset\mathcal G_k\subset\mathcal F_{k+1}$，且所有当前迭代均与相应的信息族可测。通常可为预测和校正各取一份新的独立样本；更一般地，只要上述条件成立即可。必要之处是第二份评价相对于预测后的信息无偏，而不仅仅相对于迭代开始的信息无偏。

## 93.2 基本路径不等式

固定一次迭代，简记 $x=x_k,y=y_k,x^+=x_{k+1}$、$\gamma=\gamma_k$、$\epsilon=\epsilon_k,\delta=\delta_k$。投影特征式 $p=P_C(v)$ 当且仅当 $\langle v-p,u-p\rangle\le0$ 对每个 $u\in C$ 成立，因此校正投影给

$$
2\gamma\langle F(y)+\delta,x^+-u\rangle
\le\|x-u\|^2-\|x^+-u\|^2-\|x-x^+\|^2.
$$

预测投影取比较点 $x^+$，得

$$
2\gamma\langle F(x)+\epsilon,y-x^+\rangle
\le-2\langle x-y,x^+-y\rangle.
$$

将所需内积分解为

$$
\begin{aligned}
2\gamma\langle F(y),y-u\rangle
={}&2\gamma\langle F(y)+\delta,x^+-u\rangle
+2\gamma\langle F(x)+\epsilon,y-x^+\rangle\\
&+2\gamma\langle F(y)-F(x)+\delta-\epsilon,y-x^+\rangle
-2\gamma\langle\delta,y-u\rangle ,
\end{aligned}
$$

并用恒等式 $\|x-x^+\|^2+2\langle x-y,x^+-y\rangle=\|x-y\|^2+\|x^+-y\|^2$，得到路径估计

$$
\begin{aligned}
2\gamma\langle F(y),y-u\rangle
\le{}&\|x-u\|^2-\|x^+-u\|^2-\|x-y\|^2-\|x^+-y\|^2\\
&+2\gamma\langle F(y)-F(x)+\delta-\epsilon,y-x^+\rangle
-2\gamma\langle\delta,y-u\rangle.
\end{aligned}
$$

若 $\gamma L\le1/2$，Lipschitz 交叉项至多 $(\|x-y\|^2+\|x^+-y\|^2)/2$。而噪声差交叉项由 Young 不等式控制：

$$
2\gamma\|\delta-\epsilon\|\|y-x^+\|
\le \frac14\|y-x^+\|^2+4\gamma^2\|\delta-\epsilon\|^2.
$$

从而有核心估计

$$
\boxed{\begin{aligned}
2\gamma\langle F(y),y-u\rangle\le{}&
\|x-u\|^2-\|x^+-u\|^2
-\frac12\|x-y\|^2-\frac14\|x^+-y\|^2\\
&+4\gamma^2\|\delta-\epsilon\|^2-2\gamma\langle\delta,y-u\rangle .
\end{aligned}}
$$

它在每条随机路径上、对所有比较点 $u\in C$ 同时成立。

## 93.3 固定比较点的期望估计

因为 $\epsilon$ 与 $y$ 已知于 $\mathcal G_k$，条件无偏性给 $\mathbb E[\langle\delta,y-u\rangle\mid\mathcal G_k]=0$ 对固定 $u$ 成立。在二阶矩有限时，

$$
\mathbb E[\|\delta-\epsilon\|^2\mid\mathcal F_k]
=\mathbb E[\|\delta\|^2+\|\epsilon\|^2\mid\mathcal F_k]\le2\sigma^2,
$$

因为 $\mathbb E[\langle\delta,\epsilon\rangle\mid\mathcal G_k]=0$。若 $C$ 无界，固定有限步的二阶矩仍可由确定初值、投影非扩张、$F$ 的 Lipschitz 增长及噪声二阶矩递推验证；有界情形则自动成立。

对路径不等式取期望、舍去非正平方项，有

$$
2\sum_{k<N}\gamma_k \mathbb E\langle F(y_k),y_k-u\rangle
\le\|x_0-u\|^2+8\sigma^2\sum_{k<N}\gamma_k^2.
$$

由单调性 $\langle F(u),y_k-u\rangle\le\langle F(y_k),y_k-u\rangle$。定义权重和 $S_N=\sum_{k<N}\gamma_k$ 以及平均点

$$
\overline y_N=\frac1{S_N}\sum_{k<N}\gamma_k y_k\in C.
$$

则

$$
\mathbb E\langle F(u),\overline y_N-u\rangle
\le\frac{\|x_0-u\|^2/2+4\sigma^2\sum_{k<N}\gamma_k^2}{S_N}.
$$

这是一份固定比较点的期望证书。但是计算真实的随机间隙时，比较点可能由随机输出决定，因此不能将此式左侧直接改为期望上确界。

## 93.4 统一对偶间隙的鞅差控制

现在设 $C$ 有界，直径 $D<\infty$。定义对偶间隙

$$
\operatorname{Gap}(v)=\sup_{u\in C}\langle F(u),v-u\rangle.
$$

该函数非负（取 $u=v$），且因为 $C$ 紧和 $F$ 连续，有限且连续可测。若间隙为零，给任意 $w\in C$ 取 $u=(1-t)v+tw$，$t>0$，由 $\langle F(u),v-u\rangle\le0$ 除以 $-t$ 并令 $t\downarrow0$，得变分不等式。因此该间隙确为求解问题的自然证书。

从路径估计除以2后累加，单调性给对任意 $u\in C$ 同时成立的关系

$$
S_N\langle F(u),\overline y_N-u\rangle
\le \frac{D^2}2+
2\sum_{k<N}\gamma_k^2\|\delta_k-\epsilon_k\|^2
-\sum_{k<N}\gamma_k\langle\delta_k,y_k-u\rangle .
$$

选定一个确定的 $u_0\in C$，最后一项可拆成

$$
-\sum_{k<N}\gamma_k\langle\delta_k,y_k-u_0\rangle+
\left\langle\sum_{k<N}\gamma_k\delta_k,u-u_0\right\rangle.
$$

第一项不依赖比较点且期望为零。第二项对所有 $u$ 的上界是 $D\|\sum\gamma_k\delta_k\|$。条件无偏性还给不同迭代的校正噪声鞅差正交：若 $i<j$，$\delta_i$ 已知于 $\mathcal F_j\subset\mathcal G_j$，因此 $\mathbb E\langle\delta_i,\delta_j\rangle=0$。于是

$$
\mathbb E\left\|\sum_{k<N}\gamma_k\delta_k\right\|
\le\left(\sum_{k<N}\gamma_k^2\mathbb E\|\delta_k\|^2\right)^{1/2}
\le\sigma\left(\sum_{k<N}\gamma_k^2\right)^{1/2}.
$$

在路径上取上确界，再利用以上两个估计取期望，终于得到真正的期望统一间隙：

$$
\boxed{
\mathbb E\operatorname{Gap}(\overline y_N)
\le \frac{D^2/2+4\sigma^2\sum_{k<N}\gamma_k^2+D\sigma(\sum_{k<N}\gamma_k^2)^{1/2}}{S_N}.}
$$

最后一项是因随机比较点而出现的预算；固定比较点估计不能自动省去它。

## 93.5 有限预算步长

若预先给定 $N\ge1$，且 $D,\sigma>0,L>0$，选取恒定

$$
\gamma=\min(1/(2L),\,D/(\sigma\sqrt N)).
$$

则主估计变为

$$
\mathbb E\operatorname{Gap}(\overline y_N)
\le \frac{D^2}{2N\gamma}+4\sigma^2\gamma+\frac{D\sigma}{\sqrt N}
\le\frac{LD^2}{N}+\frac{11D\sigma}{2\sqrt N}.
$$

如果 $\sigma=0$，取 $\gamma=1/(2L)$，即回到确定性倒数率。若 $L=0$，可省略第一个步长限制；当两者均为零时，对任意 $\gamma>0$ 有确定性 $D^2/(2N\gamma)$ 的估计。若 $D=0$ 则问题平凡，间隙恒零。每次迭代恰使用两次新随机评价，故 $N$ 次迭代对应 $2N$ 次评价；误差中的随机项与实际评价次数的平方根倒数同阶。

## 习题

<div data-mb-exercise="ch93-ex01">

从两个投影的最优性分别出发，推导路径不等式的精确交叉项及最终系数 $1/2,1/4,4$。

</div>
<div data-mb-exercise="ch93-ex02">

证明两次噪声的差平方条件期望至多 $2\sigma^2$，并举一个预测点依赖随机噪声的例子，说明仅有 $\mathbb E\delta=0$ 不足以使 $\mathbb E\langle\delta,y-u\rangle=0$。

</div>
<div data-mb-exercise="ch93-ex03">

严格证明统一间隙的期望估计中鞅差和的平方范数等于各二阶矩之和，指出为什么固定比较点的期望界本身不足以控制期望上确界。

</div>
<div data-mb-exercise="ch93-ex04">

对常数步长求第93.5节的显示预算，并写出若要求期望间隙至多 $\eta>0$ 时所需的一个充分迭代次数条件。

</div>
<div data-mb-exercise="ch93-ex05">

取 $C=[-1,1]$，$F(x)=x$。显式求 $\operatorname{Gap}(v)$，并用该公式把期望间隙证书转换为平均预测点的均方误差界。

</div>

[本章习题解答](SOLUTIONS.md#第九十三章)
