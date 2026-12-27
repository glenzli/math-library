# #h-aef23ee76bfeefe1 截断核维数的几何重数与稳定值

本页登记《线性代数》第180章第62行的三个局部重数结论。

命题 #h-1634141bea08f982（几何重数、行列式根重数与截断维数稳定）：设 $P$ 为方阵多项式，固定中心 $\lambda$。一次截断的核维数 $\nu_1$ 等于 $P(\lambda)$ 的实际核维数。若 $P$ 有实际 Smith 形，对角因子为 $s_i$，其在 $\lambda$ 的根重数为 $a_i$，则
$$
\operatorname{ord}_{\lambda}\det P=\sum_i a_i.
$$
对于所有 $k\ge\operatorname{ord}_{\lambda}\det P$，有 $\nu_k=\operatorname{ord}_{\lambda}\det P$。

证明：模一次幂的商由常数项求值与基域同构。它把截断矩阵和相应向量送到在 $\lambda$ 求值的矩阵和向量，并限制为两核之间的线性同构。对实际 Smith 等式取行列式，左右变换的行列式是多项式单位，在 $\lambda$ 没有根；对对角因子的乘积使用根重数的可加性。最后，当 $k$ 达到根重数总和时，每个 $\min(k,a_i)$ 都等于 $a_i$。
