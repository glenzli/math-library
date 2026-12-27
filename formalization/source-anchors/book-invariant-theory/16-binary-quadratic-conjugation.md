# #h-fbf9b308e1a4a8ae 二元二次型合同与无迹矩阵共轭
教材来源为 Git 修订 `6f5a19e170b589dbc7039c4d81e8218145062592` 的 `books/invariant-theory/16_binary_quadratic_discriminants_and_closed_orbits.md` 第 7–24 行。

命题 #h-212c67f7d4dd66a9（二次型合同可写成无迹矩阵共轭）：取二元二次型 $f(x,y)=Ax^2+Bxy+Cy^2$，令 $Q_f=\begin{pmatrix}A&B/2\\ B/2&C\end{pmatrix}$，$J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，$M_f=JQ_f$。则 $f\mapsto M_f$ 是二元二次型空间到无迹二阶矩阵空间的线性同构。若 $g\in\mathrm{SL}_2$，对列向量的实际右替换 $(f\cdot g)(z)=f(gz)$ 满足 $M_{f\cdot g}=g^{-1}M_fg$。普通判别式 $\Delta_2(f)=B^2-4AC$ 等于 $-4\det Q_f=-4\det M_f$，并且 $M_f^2=(\Delta_2(f)/4)I$。教材取复数域，这些计算也适用于特征不为二的域。

证明：用关联对称双线性型得到 $Q_f$，直接评价 $z^{\mathsf T}Q_fz$ 恢复普通系数。对称性使 $JQ_f$ 的迹为零；反向，无迹矩阵左乘 $-J$ 后对称，并规定了唯一的二次型。因 $(-J)J=J(-J)=I$，两向构造互逆。右替换给出 $Q_{f\cdot g}=g^{\mathsf T}Q_fg$，而行列式为一时伴随矩阵等于 $g^{-1}$，其二阶公式给出 $Jg^{\mathsf T}=g^{-1}J$，得到所述共轭方向。由 $\det J=1$ 和无迹二阶矩阵的平方公式，得到判别式等式及平方公式。特别地，在同构下，零判别式的非零二次型对应非零平方为零的矩阵。
