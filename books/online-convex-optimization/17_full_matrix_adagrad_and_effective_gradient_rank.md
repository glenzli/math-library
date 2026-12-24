# 第十七章　梯度不沿坐标轴时：满矩阵 AdaGrad 怎样记方向的账

两个传感器的读数常一起升降。如果每次梯度都平行于 $(1,1)$，对角步长会看到两个坐标在变，却不会知道真正需要调整的只有一个方向。第七章的逐坐标方法适合坐标本身有意义的决策盒；本章把累计梯度平方和换成整张矩阵，并取它的平方根。这样，任意旋转后都得到同一种规则，已经出现多少个独立方向也能直接写进后悔界。这次只要求普通凸损失，没有上一章可抵消势差的二次下界。为此必须证明两件事：换度量的代价不会反向，沿新方向所走的步也不会反复收费。

## 17.1 平方根度量为什么随数据一起增长

保持固定紧凸决策集 $K$ 和直径 $D>0$。第 $t$ 轮先给出 $x_t\in K$，见到凸损失后选择一个有限次梯度 $g_t$，满足 $f_t(u)\ge f_t(x_t)+g_t^\top(u-x_t)$ 对所有 $u\in K$。选 $\delta,\eta>0$，定义
$$
S_0=\delta^2 I,\qquad S_t=S_{t-1}+g_tg_t^\top,\qquad A_t=S_t^{1/2}.
$$
这里的平方根是由正特征值得到的正定矩阵平方根，不是逐元素开方。更新采用
$$
x_{t+1}=\Pi_K^{A_t}(x_t-\eta A_t^{-1}g_t).
\tag{17.1}
$$
和上一章一样，当前梯度只用于下一轮。零梯度留在原地；正岭参数使任何轮都可解矩阵方程。

**引理 17.1（矩阵平方根不反转半正定次序）。** 对 $P\succeq Q\succ0$，其中符号表示实对称矩阵之差半正定，有 $P^{1/2}\succeq Q^{1/2}$。

**证明。** $P\succeq Q$ 时，将 $P$ 以 $Q^{-1/2}$ 作合同变换，得到不小于 $I$ 的矩阵；取逆后不大于 $I$。再作合同变换便给 $P^{-1}\preceq Q^{-1}$。对标量 $\lambda>0$，以 $s=\lambda t^2$ 换元可得
$$
\sqrt\lambda=\frac{1}{\pi}\int_0^\infty \frac{\lambda}{\lambda+s}\,\frac{ds}{\sqrt s}.
$$
用实对称谱分解在每个特征值上应用这条积分，即得矩阵公式。因为 $P+sI\succeq Q+sI$，
$$
P(P+sI)^{-1}=I-s(P+sI)^{-1}\succeq I-s(Q+sI)^{-1}=Q(Q+sI)^{-1}.
$$
积分权重非负，对每个固定向量取二次型再积分，保持该次序，得到结论。

特别地，$A_t-A_{t-1}$ 半正定；这不是说 $A_t$ 和 $A_{t-1}$ 可同时对角化。证明所需的正性来自半正定次序，而不是哪一组本来就在坐标轴上。

## 17.2 一个迹平方差支付自适应步的代价

**引理 17.2（不需要交换顺序的迹上界）。** 若 $X,Y$ 是实对称正定矩阵，则
$$
\operatorname{tr}(X^{-1}(X^2-Y^2))\le 2\operatorname{tr}(X-Y).
\tag{17.2}
$$
令 $X=A_t,Y=A_{t-1}$，得到 $g_t^\top A_t^{-1}g_t\le2\operatorname{tr}(A_t-A_{t-1})$。

**证明。** 展开非负量
$$
\|X^{-1/2}(X-Y)\|_F^2
=\operatorname{tr}\bigl((X-Y)X^{-1}(X-Y)\bigr)
=\operatorname{tr}X-2\operatorname{tr}Y+\operatorname{tr}(X^{-1}Y^2).
$$
最后一项用的是迹的循环不变性，不是把两个矩阵交换。把右端改写成 $2\operatorname{tr}(X-Y)-\operatorname{tr}(X^{-1}(X^2-Y^2))$，得到式（17.2）。代入后 $X^2-Y^2=g_tg_t^\top$，其带权迹就是上式中的二次型。

**定理 17.3（满矩阵自适应后悔界）。** 对每个固定 $u\in K$，式（17.1）的后悔量满足
$$
R_T(u)\le\frac{\delta}{2\eta}\|x_1-u\|^2+
   \left(\frac{D^2}{2\eta}+\eta\right)\operatorname{tr}(A_T-A_0).
\tag{17.3}
$$

**证明。** 像上一章一样展开投影距离，用次梯度不等式得到
$$
f_t(x_t)-f_t(u)\le\frac{\|x_t-u\|_{A_t}^2-\|x_{t+1}-u\|_{A_t}^2}{2\eta}
+\frac{\eta}{2}g_t^\top A_t^{-1}g_t.
$$
记 $d_t=x_t-u$，将分子的势差逐轮相加，得到
$$
\|d_1\|_{A_0}^2+\sum_{t=1}^T d_t^\top(A_t-A_{t-1})d_t
      -\|d_{T+1}\|_{A_T}^2.
$$
由引理 17.1，中间矩阵半正定，故每一项有上界 $\|d_t\|^2\operatorname{tr}(A_t-A_{t-1})\le D^2\operatorname{tr}(A_t-A_{t-1})$。舍去最后的负项，再利用引理 17.2 给第二组代价求和，就得到式（17.3）。

## 17.3 由有效的梯度方向数，而非坐标数，解释上界

**推论 17.4（梯度秩的平方根界）。** 设 $r=\operatorname{rank}(\sum_{t=1}^T g_tg_t^\top)$；其正特征值为 $\lambda_i$，则
$$
\operatorname{tr}(A_T-A_0)
=\sum_{i=1}^r\bigl(\sqrt{\delta^2+\lambda_i}-\delta\bigr)
\le \sqrt{r\sum_{t=1}^T\|g_t\|^2}.
$$
取 $\eta=D/\sqrt2$，因此 $R_T(u)\le \delta D/\sqrt2+\sqrt2 D\sqrt{r\sum_t\|g_t\|^2}$。

**证明。** $S_T=\delta^2 I+\sum_tg_tg_t^\top$ 的谱由该累积矩阵的谱直接平移；零特征值只给 $\delta$，与 $A_0$ 的相应部分抵消。对 $\lambda\ge0$，$\sqrt{\delta^2+\lambda}-\delta\le\sqrt\lambda$。对 $\sqrt{\lambda_i}$ 用 Cauchy–Schwarz，再用迹等于特征值之和，得到所求；$r=0$ 时差迹为零。参数代入式（17.3），并用 $\|x_1-u\|\le D$ 即得后悔界。

**例题 17.5（旋转同一排梯度，差迹不变）。** 若 $g_t=a_t v$、$\|v\|=1$，记 $L=\sum_t a_t^2$，满矩阵差迹就是 $\sqrt{\delta^2+L}-\delta$，无论 $v$ 朝哪个方向。若 $v=(1,\ldots,1)^\top/\sqrt d$，仅留累积矩阵对角线时，对应的差迹变为 $d(\sqrt{\delta^2+L/d}-\delta)$；把 $\delta$ 降到零，分别是 $\sqrt L$ 与 $\sqrt{dL}$。这不是说满矩阵一定更快：第七章还能把不同坐标的宽度分别记账，而式（17.3）用了一个共同的欧氏直径；满矩阵更新本身也更贵。它真正捕捉的是梯度方向的相关性。虽然可以讨论 $\delta\downarrow0$ 时的界，不可直接以 $\delta=0$ 代入式（17.1）的普通逆矩阵。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 取 $S_0=I$、$g_1=(\sqrt3,0)^\top$、$g_2=(0,\sqrt8)^\top$。准确算出两轮的 $A_t$、$g_t^\top A_t^{-1}g_t$，并与式（17.2）累计得到的上界比较。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 取 $X=\begin{pmatrix}3&1\\1&3\end{pmatrix}$ 和 $Y=\operatorname{diag}(1,2)$。证明它们不交换；直接计算式（17.2）两边，并验证 $X^2-Y^2$ 是正定矩阵。这说明哪一步不能直接套标量逐项法？

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 设 $Q$ 是正交矩阵，把 $K$、初始决策和整个梯度序列同时以 $Q$ 旋转。证明式（17.1）的决策序列也恰好以 $Q$ 旋转，并说明初始岭取 $\delta^2 I$ 在这里有何作用。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 设 $v,w$ 正交且都是单位向量，每两轮重复 $a v,b w$，共 $2n$ 轮，$a,b$ 均非零。算出差迹；再令 $\delta\downarrow0$，说明所得量何时达到推论 17.4 的 Cauchy–Schwarz 上界。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 在二维单位闭球上取 $x_1=0$、$\delta=\eta=1$，每轮的线性损失恒为 $f_t(x)=e_1^\top x$，即预测向量的第一坐标。写出第 $2,3$ 轮的决策，并求 $T\ge2$ 时相对 $(-1,0)$ 的真实后悔量。它一定要随差迹一起增长吗？

</div>
