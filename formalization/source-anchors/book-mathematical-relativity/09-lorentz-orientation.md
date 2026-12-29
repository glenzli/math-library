# #h-68a23136d6e07a34 保持取向和未来时向的 Lorentz 变换分类

教材来源为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的 `books/mathematical-relativity/01_minkowski_plane_and_lorentz_transformations.md`。线性同构取时间、空间坐标的标准基，boost 沿用 @h-6485816e789a9576 的符号。

习题 #h-5d4fe6755a2a5f99（Lorentz 变换何时为唯一的 boost）：设 $L$ 是可逆实线性映射并对每个向量保持 $q$。证明 $L$ 的标准矩阵恰是唯一一个 $B_\eta$，当且仅当 $\det L=1$ 且 $L(1,0)$ 的第一坐标严格为正。分别举出只满足其中一个条件的 Lorentz 变换。

解答 #h-b9c8ffc0d851dad3（对应 @h-5d4fe6755a2a5f99）：因为 boost 的行列式为 1、标准第一列为 $(\cosh\eta,\sinh\eta)$，所以两个条件都成立。反过来记第一列为 $u=(a,b)$。由于 $q(u)=1$ 且 $a>0$，$a+b>0$。取 $\eta=\ln(a+b)$，用 $(a+b)(a-b)=1$ 得到第一列 $(\cosh\eta,\sinh\eta)$。第二列与 $u$ 正交，按 @h-79c6eeff635f3cc5 形如 $\lambda(b,a)$。两列的行列式为 $\lambda(a^2-b^2)=\lambda$，因此 $\lambda=1$。参数唯一性来自 @h-392609e716ead772。空间反射 $(t,x)\mapsto(t,-x)$ 保持第一时间坐标为正，行列式为 $-1$；全体反号 $(t,x)\mapsto(-t,-x)$ 的行列式为 1，第一时间坐标为负。两者均为实际保持 $q$ 的实线性同构。
