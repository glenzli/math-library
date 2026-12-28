# #h-c28848f551f859d5 用最小多项式构造矩阵符号函数


设复方阵 $A$ 的所有特征值实部非零。矩阵符号 $S$ 在实部为正与为负的两侧广义特征空间直和上分别等于单位算子与负单位算子。

定理 #h-7d2c1718e8a3c820（定理193.2）。将实际最小多项式写成 $m_A(z)=\prod_{\lambda\in\sigma(A)}(z-\lambda)^{k_\lambda}$。存在多项式 $f$，对每个 $\lambda$ 满足 $f\equiv\epsilon_\lambda\pmod{(z-\lambda)^{k_\lambda}}$，其中 $\epsilon_\lambda$ 等于 $\operatorname{Re}\lambda$ 的符号。满足这些条件的多项式模 $m_A$ 唯一，且任一代表都满足 $f(A)=S$。

各个主因子两两互素，因此中国剩余定理给出代表。任意两个代表之差被全部主因子整除，所以也被其乘积 $m_A$ 整除。对实部非零的根 $\lambda$，把对应同余代入原矩阵后，差在该根的广义特征空间上为零，故评价在该空间上恰为 $\epsilon_\lambda I$。
