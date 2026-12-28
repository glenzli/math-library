# #h-c6f13d9212d28f19 右半平面的 Cayley 谱变换

教材来源为 Git 修订 `a048ed04dad3b3b37b8759a0cd839fa952233ef3` 的 `books/linear-algebra/194_newton_matrix_sign_iteration.md` 第 7–16 行。

命题 #h-e60a118540e3e7ca（Cayley 变换的谱）。若复方阵 $B$ 的谱在开右半平面，则 $B+I$ 可逆。对真正的乘积 $R=(B-I)(B+I)^{-1}$，$\sigma(R)$ 在开单位圆盘内，故 $\rho(R)<1$。相应的标量恒等式为
$$
|\lambda+1|^2-|\lambda-1|^2=4\operatorname{Re}\lambda .
$$

**证明。** $-1$ 不在 $B$ 的谱中，所以 $B+I$ 可逆。对 $w\in\sigma(R)$，$wI-R$ 不可逆，因而乘上可逆的 $B+I$ 后依然不可逆。这个乘积等于 $w(B+I)-(B-I)$。若 $w=1$ 就得到可逆矩阵 $2I$，矛盾。否则令 $\lambda=(w+1)/(1-w)$，乘积等于 $(w-1)(B-\lambda I)$，所以 $\lambda$ 属于 $B$ 的谱，且 $w=(\lambda-1)/(\lambda+1)$。平方范数展开给出上式，结合 $\operatorname{Re}\lambda>0$ 得 $|w|<1$。非空复矩阵谱的最大模在谱中取到；空谱的谱半径为零。于是谱半径严格小于一。
