# 习题解答

## 第一章　把猜到的多项式下界交给矩阵核对

<div data-mb-solution="pmo-01-sol01" data-mb-for="pmo-01-ex01">

**解答 1.1。** 展开得到 $v_2^{\mathsf T}Q(s)v_2=1+sx^2-sx^2+x^4=1+x^4$。$x$ 对应的单独对角项要求 $s\ge0$，余下二阶块的特征值为 $1\pm s/2$，所以可行范围是 $0\le s\le2$。取 $s=0$，得到 $1^2+(x^2)^2$。取 $s=2$，得到 $(1-x^2)^2+(\sqrt2 x)^2$。两张矩阵不同，所表示的多项式相同。

</div>

<div data-mb-solution="pmo-01-sol02" data-mb-for="pmo-01-ex02">

**解答 1.2。** 配方给 $f-3=3(x-2)^2$。按 $1,x$ 排列的 Gram 矩阵为 $\begin{pmatrix}12&-6\\-6&3\end{pmatrix}=3(-2,1)^{\mathsf T}(-2,1)\succeq0$。取点 $x=2$ 的求值矩向量 $(1,2,4)$，其矩矩阵为 $(1,2)^{\mathsf T}(1,2)\succeq0$，矩目标为 $3(4)-12(2)+15=3$。由同值证书，$3$ 是两个半定问题的值，也是原最小值。

</div>

<div data-mb-solution="pmo-01-sol03" data-mb-for="pmo-01-ex03">

**解答 1.3。** 有 $x^4-2x^2+1=(x^2-1)^2$，所以目标至少为 $-1$，在 $x=1,-1$ 取到。把两点求值等权平均，得到 $m=(1,0,1,0,1)$，$L_m(f)=1-2=-1$。矩矩阵为

$$
\begin{pmatrix}1&0&1\\0&1&0\\1&0&1\end{pmatrix}.
$$

第一列和第三列相同，前两列线性无关，所以秩为二。它是两个不同点的矩矩阵的平均，因而半正定。

</div>

<div data-mb-solution="pmo-01-sol04" data-mb-for="pmo-01-ex04">

**解答 1.4。** $M_2(m)=\operatorname{diag}(1,0,t)$，故半正定恰等价于 $t\ge0$。若一个随机变量有这些矩，由 $\mathbb E x^2=0$ 及 $x^2\ge0$ 可知 $x=0$ 几乎处处，故必有 $\mathbb E x^4=0$，即 $t=0$。反过来，原点的点质量满足 $m=(1,0,0,0,0)$，所以只有 $t=0$ 可以实现。

</div>

<div data-mb-solution="pmo-01-sol05" data-mb-for="pmo-01-ex05">

**解答 1.5。** 目标是平方和，且在 $(1,1)$ 取到零，所以最小值为零。令 $M=M_1(m)$，按 $1,x,y$ 排列。若矩目标也为零，两个非负项 $u^{\mathsf T}Mu$ 和 $v^{\mathsf T}Mv$ 都必须为零，其中 $u=(0,1,-1)^{\mathsf T}$、$v=(-2,1,1)^{\mathsf T}$。对半正定矩阵，谱分解表明二次型为零时对应的向量在核中，故 $Mu=Mv=0$。第一式说明 $x,y$ 两列相同，第二式说明它们的和等于常数列的两倍，所以三列相同。再用 $m_0=1$ 和对称性，得 $M$ 的所有元素都是 $1$，秩为一。

</div>

## 第二章　在可行域内使用约束给出的非负性

<div data-mb-solution="pmo-02-sol01" data-mb-for="pmo-02-ex01">

**解答 2.1。** 有 $1-x=\tfrac12(1-x)^2+\tfrac12(1-x^2)$，所以零是一个一阶可行下界。取 $x=1$ 的求值矩 $m=(1,1,1)$，其矩矩阵为 $(1,1)^{\mathsf T}(1,1)\succeq0$。局部化矩阵是标量 $L_m(1-x^2)=1-1=0$。矩目标 $L_m(1-x)=0$，所以两边都达到零，原问题也在 $x=1$ 达到该值。

</div>

<div data-mb-solution="pmo-02-sol02" data-mb-for="pmo-02-ex02">

**解答 2.2。** 写 $m_0=1$。$M_1(m)=\begin{pmatrix}1&m_1\\m_1&m_2\end{pmatrix}\succeq0$ 等价于 $m_2\ge m_1^2$，局部化标量 $L_m(x-x^2)=m_1-m_2$ 必须非负。因此全部条件为 $m_1^2\le m_2\le m_1$，其中 $m_1$ 必在 $[0,1]$。当 $m_1=1/2$，可取 $1/4\le m_2\le1/2$。对所有可行矩，
$L_m((x-1/2)^2)=m_2-m_1+1/4\ge (m_1-1/2)^2\ge0$。取 $m=(1,1/2,1/4)$ 达到零，它来自点 $1/2$。

</div>

<div data-mb-solution="pmo-02-sol03" data-mb-for="pmo-02-ex03">

**解答 2.3。** 按 $1,x,y$ 排列，矩矩阵是分块对角矩阵 $\operatorname{diag}(1,Rbb^{\mathsf T})$，其中 $b=(1,-1)^{\mathsf T}$，因而 $R\ge0$ 时半正定。每个约束生成元次数为一，在一阶仅有标量局部化矩阵，比如 $L_m(1-x)=1$。其他三个标量也都是 $1$，故这些矩向量全部可行。目标矩值为 $1+ m_{11}=1-R$，令 $R\to+\infty$，得下确界 $-\infty$。由弱对偶，这组生成元在一阶无法给出有限下界证书。

</div>

<div data-mb-solution="pmo-02-sol04" data-mb-for="pmo-02-ex04">

**解答 2.4。** 对任意非零 $\alpha$ 且 $|\alpha|\le r$，选 $\alpha_j\ge1$ 的坐标 $j$，令 $e_j$ 是该坐标方向的单位多重指标。矩矩阵给 $m_{2\alpha}\ge0$，第 $j$ 个局部化矩阵的对角元给

$$
0\le L_m\bigl((1-x_j^2)x^{2(\alpha-e_j)}\bigr)
  =m_{2(\alpha-e_j)}-m_{2\alpha}.
$$

递减指数直到 $m_0=1$ 得 $0\le m_{2\alpha}\le1$。给定 $|\gamma|\le2r$，把它拆为两个次数都至多 $r$ 的非负多重指标之和 $\gamma=\alpha+\beta$，例如先从 $\gamma$ 中取总次数 $\min(r,|\gamma|)$ 作为 $\alpha$，剩余作 $\beta$。由矩矩阵半正定的二阶主子式不等式，

$$
|m_\gamma|^2=|M_r(m)_{\alpha\beta}|^2\le m_{2\alpha}m_{2\beta}\le1.
$$

当 $\alpha=\beta$ 时这条界直接来自对角元。于是可行矩集有界，同时它是线性等式和闭半正定条件的交集，所以闭。原点求值矩给非空性，线性矩目标在这个紧集上达到最小值。

</div>

<div data-mb-solution="pmo-02-sol05" data-mb-for="pmo-02-ex05">

**解答 2.5。** 反射 $x\mapsto-x$ 保持 $g_1,g_2$。代入一阶证书得
$(1+x)(1-y)+1/2=\tfrac12(1+x-y)^2+\tfrac12g_1+\tfrac12g_2$。同样反射矩向量，令新的 $m_{10}=-1/2,\ m_{01}=1/2,\ m_{11}=1/2$，保持 $m_0=m_{20}=m_{02}=1$。它的矩矩阵由原可行矩矩阵用 $\operatorname{diag}(1,-1,1)$ 左右相乘得到，故半正定，两个局部化标量仍为零。新目标矩值为 $1+m_{10}-m_{01}-m_{11}=-1/2$。加入 $g_1g_2\ge0$ 后，用二阶证书

$$
(1+x)(1-y)=\frac14\left[(1+x)^2(1-y)^2
       +(1+x)^2g_2+g_1(1-y)^2+g_1g_2\right]\ge0\quad\text{在盒域上}.
$$

取盒域内的点 $(-1,0)$，目标为零。故二阶证书给出精确下界。

</div>
