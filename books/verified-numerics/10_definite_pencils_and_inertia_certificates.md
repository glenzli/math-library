# 第十章　当内积也变了，怎样给广义特征值点数

有限元和振动计算常给出一对对称矩阵 $A,B$。特征值不是从 $A$ 单独读出，而是由 $Ax=\lambda Bx$ 决定；其中 $B$ 给不同方向的长度赋了不同权重。若 $B$ 确实正定，可以把第八章的惯性计数移到这个问题上，无需在计算中亲自对 $B$ 开平方。首先要审查的，正是「确实正定」这个前提。

## 10.1 先验收质量矩阵，再改写问题

设 $A,B$ 实对称且 $B$ 正定。广义特征值是实对称矩阵 $C=B^{-1/2}AB^{-1/2}$ 的特征值，因为 $y=B^{1/2}x$ 将 $Ax=\lambda Bx$ 改写为 $Cy=\lambda y$。这个论证说明变换存在，不表示数值实现中必须显式形成 $B^{-1/2}$。

**命题 10.1（近似 Cholesky 因子的正定证书）。** 取可逆候选因子 $L$，若已经验证
$$
\|L^{-1}(B-LL^{\mathsf T})L^{-\mathsf T}\|_2\le\delta<1 ,
$$
则
$$
(1-\delta)LL^{\mathsf T}\preceq B\preceq(1+\delta)LL^{\mathsf T}.
\tag{10.1}
$$
这里 $\preceq$ 比较相应二次型。尤其 $B$ 正定。

**证明。** 缩放后的误差 $E=L^{-1}(B-LL^{\mathsf T})L^{-\mathsf T}$ 是实对称的，谱在 $[-\delta,\delta]$ 内。于是 $(1-\delta)I\preceq I+E\preceq(1+\delta)I$，左右作 $L$ 的合同变换就是 (10.1)。在浮点计算中，可验证三角求解并用 Frobenius 范数作算子范数上界；若误差上界未能小于一，结论是这次证书失败，而不是已证明 $B$ 非正定。

## 10.2 在移位矩阵上验证惯性

**定理 10.2（广义特征值的计数）。** 对 $\sigma\in\mathbb R$，记矩阵 $A-\sigma B$ 的负、零惯性分别为 $n_-(\sigma),n_0(\sigma)$。则
$$
\#\{\lambda_i<\sigma\}=n_-(\sigma),\qquad
\#\{\lambda_i=\sigma\}=n_0(\sigma).
\tag{10.2}
$$
特别地，闭区间 $[a,b]$ 的计数是 $n_-(b)+n_0(b)-n_-(a)$；若两个端点都不是特征值，只需比较两处的负惯性。

**证明。** $A-\sigma B=B^{1/2}(C-\sigma I)B^{1/2}$，两者由可逆矩阵合同，所以有同一惯性。$C$ 的谱分解告诉我们，$C-\sigma I$ 的负方向和零空间分别来自小于、等于 $\sigma$ 的特征值。按区间端点相减即得。

计算上可以对称地消去 $A-\sigma B$。若单个对角主元经过区间验证不跨零，继续用标量消元。若主元为零却有非零的非对角耦合，则可能要先对称地换行列，或改用非奇异的 $2\times2$ 主块。写矩阵成 $\begin{pmatrix}D&W\\W^{\mathsf T}&R\end{pmatrix}$，其中 $D$ 可逆；完成平方即与 $\operatorname{diag}(D,R-W^{\mathsf T}D^{-1}W)$ 合同。故已知 $D$ 的惯性就可继续计数。对一个实对称二阶块，$\det D<0$ 表示正负各一；$\det D>0$ 时，两符号相同，由 $\operatorname{tr}D$ 判定。若区间尚未能认证这个块的非奇异性或符号，可提高精度或换一个移位点；不能用人为的小量替代零就宣称得到严格计数。

具体到 $2\times2$ 矩阵 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$，首个标量主元为零，但矩阵非奇异且正负各一。把「首个主元为零」当成「移位碰到了特征值」，就会把这个计数弄错。对称块主元的经典数值方法见 [Bunch 与 Kaufman](https://doi.org/10.1090/S0025-5718-1977-0428694-0)。

## 10.3 附近的一个根与整个谱的误差

**命题 10.3（带权残差证书）。** 若 $x^{\mathsf T}Bx=1$ 且 $r=Ax-\mu Bx$，则
$$
\min_i|\lambda_i-\mu|\le\|B^{-1/2}r\|_2
\le (1-\delta)^{-1/2}\|L^{-1}r\|_2
\tag{10.3}
$$
其中后一项需要命题 10.1 的证书。若 $x$ 未按 $B$ 归一，第一项的右侧须除以 $(x^{\mathsf T}Bx)^{1/2}$。

**证明。** 令 $y=B^{1/2}x$，则 $(C-\mu I)y=B^{-1/2}r$ 且 $\|y\|_2=1$。在 $C$ 的特征基展开，残差各分量乘上相应的 $\lambda_i-\mu$，立刻给出最小距离界。由 (10.1)，$B^{-1}\preceq (1-\delta)^{-1}L^{-\mathsf T}L^{-1}$，对 $r$ 作二次型比较便得第二项。这一步只说明附近至少有一个值；要知道编号及重数仍应用惯性计数。

最后，若 $A\succeq0$，以 $\widetilde B=LL^{\mathsf T}$ 代替 $B$ 得到的广义特征值记作 $\widetilde\lambda_i$。由正分母与非负分子下的 Rayleigh 商比较和最小最大值原理，
$$
\frac{\widetilde\lambda_i}{1+\delta}\le \lambda_i\le
\frac{\widetilde\lambda_i}{1-\delta}.
\tag{10.4}
$$
这项比较要求 $A$ 半正定；若 $A$ 有负谱，负 Rayleigh 商乘上两个倒数时，界的方向就不能照搬。惯性公式 (10.2) 和残差式 (10.3) 本身不要求 $A$ 半正定。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 取 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，$B=\operatorname{diag}(1,2)$。求广义特征值；不用特征向量，通过移位 $1$ 和 $2$ 的惯性核对 $(1,2)$ 内没有值。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 取 $B=\begin{pmatrix}4&1/10\\1/10&1\end{pmatrix}$、$L=\operatorname{diag}(2,1)$，求命题 10.1 的误差上界，并对 $r=(2,1)^{\mathsf T}$ 给出 $\|B^{-1/2}r\|_2$ 的严格上界。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 若 $A=\operatorname{diag}(1,4)$、$\widetilde B=I$，且 $(1-1/5)I\preceq B\preceq(1+1/5)I$，给出 (10.4) 对两个值的区间。再以负定 $A$ 举例说明，不能直接照搬非负谱的写法。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 取 $B=I$、$A=\begin{pmatrix}1&1&0\\1&1&1\\0&1&3\end{pmatrix}$。在移位 $\sigma=1$ 处首个对角主元为零，用左上 $2\times2$ 主块消去并求惯性。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 令 $A=\operatorname{diag}(1,2,2,5)$、$B=\operatorname{diag}(1,2,1,1)$。只用端点 $1,2$ 的惯性分别给出 $[1,2]$ 与 $(1,2)$ 的特征值数目（计重数）。

</div>
